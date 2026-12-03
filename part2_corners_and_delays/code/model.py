"""Learning dynamics of the Basins paper (main.tex, Section 2), written from the
paper's definitions, independent of the archive's scripts.

dot p_i = S p_i^2 (1-p_i)^2 g(p_i, p_j)
g(x,y)  = V_x(x,y) + y r'(xy)
V       = tau w(Q1) + (1-2tau) w(Q2) + tau w(Q3)
Q3 = rho x y + (1-x)(1-y),  Q2 = Q3 + eta (1-x) y,  Q1 = Q2 + eta x (1-y)
r(s)    = [(G-S) w(rho s) - lam L w((1-rho) s)] / S
"""
import numpy as np


class Weight:
    """Probability weighting w with derivatives."""

    def __init__(self, kind="power", **kw):
        self.kind, self.kw = kind, kw

    def w(self, q):
        k = self.kw
        if self.kind == "power":
            return q ** k["gamma"]
        if self.kind == "prelec":
            return np.exp(-(-np.log(q)) ** k["alpha"])
        if self.kind == "shift":  # ((q+a)^g - a^g)/((1+a)^g - a^g)
            a, g = k["a"], k["gamma"]
            return ((q + a) ** g - a ** g) / ((1 + a) ** g - a ** g)
        if self.kind == "mix":  # convex mixture of power weights
            return sum(c * q ** g for c, g in zip(k["c"], k["gammas"]))
        raise ValueError(self.kind)

    def dw(self, q):
        k = self.kw
        if self.kind == "power":
            g = k["gamma"]
            return g * q ** (g - 1)
        if self.kind == "prelec":
            al = k["alpha"]
            u = -np.log(q)
            return np.exp(-u ** al) * al * u ** (al - 1) / q
        if self.kind == "shift":
            a, g = k["a"], k["gamma"]
            return g * (q + a) ** (g - 1) / ((1 + a) ** g - a ** g)
        if self.kind == "mix":
            return sum(c * g * q ** (g - 1) for c, g in zip(k["c"], k["gammas"]))
        raise ValueError(self.kind)

    def d2w(self, q, h=1e-6):
        k = self.kw
        if self.kind == "power":
            g = k["gamma"]
            return g * (g - 1) * q ** (g - 2)
        if self.kind == "shift":
            a, g = k["a"], k["gamma"]
            return g * (g - 1) * (q + a) ** (g - 2) / ((1 + a) ** g - a ** g)
        if self.kind == "mix":
            return sum(c * g * (g - 1) * q ** (g - 2) for c, g in zip(k["c"], k["gammas"]))
        # central difference fallback
        return (self.dw(q + h) - self.dw(q - h)) / (2 * h)


class Game:
    def __init__(self, w, G, L, S, rho, eta, tau, lam, Cshift=0.0):
        self.W = w
        self.G, self.L, self.S = G, L, S
        self.rho, self.eta, self.tau, self.lam = rho, eta, tau, lam
        self.Cshift = Cshift  # adds Cshift * w(rho s) to r (power: C -> C + Cshift)

    def Qs(self, x, y):
        rho, eta = self.rho, self.eta
        Q3 = rho * x * y + (1 - x) * (1 - y)
        Q2 = Q3 + eta * (1 - x) * y
        Q1 = Q2 + eta * x * (1 - y)
        d3 = rho * y - (1 - y)
        d2 = d3 - eta * y
        d1 = d2 + eta * (1 - y)
        return (Q1, Q2, Q3), (d1, d2, d3)

    def rprime(self, s):
        W, rho = self.W, self.rho
        # r gets + Cshift * w(rho s); under power weighting this is C -> C + Cshift
        a = (self.G - self.S) / self.S + self.Cshift
        return a * rho * W.dw(rho * s) - self.lam * self.L / self.S * (1 - rho) * W.dw((1 - rho) * s)

    def g(self, x, y):
        tau = self.tau
        (Q1, Q2, Q3), (d1, d2, d3) = self.Qs(x, y)
        dw = self.W.dw
        Vx = tau * dw(Q1) * d1 + (1 - 2 * tau) * dw(Q2) * d2 + tau * dw(Q3) * d3
        return Vx + y * self.rprime(x * y)

    def D(self, z):
        return z * self.g(z, z)

    def X(self, x, y, h=1e-7):
        return (self.g(x, y + h) - self.g(x, y - h)) / (2 * h)

    def C_power(self):
        gm = self.W.kw["gamma"]
        return (self.G - self.S - self.lam * self.L * ((1 - self.rho) / self.rho) ** gm) / self.S + self.Cshift

    def logit_field(self, t, th):
        p = 1 / (1 + np.exp(-th))
        return [self.S * p[0] * (1 - p[0]) * self.g(p[0], p[1]),
                self.S * p[1] * (1 - p[1]) * self.g(p[1], p[0])]


def R_tau(game, z):
    """Power weighting: D(z) = gamma rho^gamma z^{2gamma} (C - R_tau(z))."""
    gm = game.W.kw["gamma"]
    return game.C_power() - game.D(z) / (gm * game.rho ** gm * z ** (2 * gm))
