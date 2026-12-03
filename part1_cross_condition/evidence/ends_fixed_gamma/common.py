"""Shared mpmath formulas for the fixed-gamma ends (ends_fixed_gamma/).
Notation as in proofs_lottery_sharing.tex and cap/verify_p1.py:
  delta = 1-s,  A = rho s^2 + delta^2 + 2 eta s delta,  B = rho s^2 + delta^2,  Qd = rho s^2 + delta^2 + eta s delta,
  m1 = eta s - rho s + (1-eta) delta,  m3 = delta - rho s,  m2 = rho s - delta - eta s,
  F_R = tau (m1 A^-k + m3 B^-k) - (1-2 tau) m2 Qd^-k,    R_tau = s^(1-2g) rho^-g F_R,
  G_R = (1-2g) F_R + s dF_R/ds,                          R_tau' = s^(-2g) rho^-g G_R.
  X/(S g) = g s^(1-2g) F_R (xy)^-k + sum_k w_k Q_k^(g-2) [k varrho_k + g c_k Q_k]   (C = R_tau(s)),
  with a = 1-x, b = 1-y:  Q3 = rho xy + ab, Q2 = Q3 + eta a y, Q1 = Q2 + eta x b,
  varrho = (rho-eta^2, rho, rho), c = (1+rho-2eta, 1+rho-eta, 1+rho), w = (tau, 1-2tau, tau)."""
import mpmath as mp
mp.mp.dps = 60

def FG(g, tau, eta, rho, dl):
    k = 1 - g; s = 1 - dl
    rs2 = rho*s*s; d2 = dl*dl; esd = eta*s*dl
    A = rs2 + d2 + 2*esd; Bq = rs2 + d2; Q = rs2 + d2 + esd
    m1 = eta*s - rho*s + (1-eta)*dl; m3 = dl - rho*s; m2 = rho*s - dl - eta*s
    Ag, Bg, Qg = A**(-k), Bq**(-k), Q**(-k)
    w2 = 1 - 2*tau
    F = tau*(m1*Ag + m3*Bg) - w2*m2*Qg
    A1 = 2*rho*s - 2*dl + 2*eta*(dl - s); B1 = 2*rho*s - 2*dl; Q1 = 2*rho*s - 2*dl + eta*(dl - s)
    m1p = 2*eta - rho - 1; m3p = -1 - rho; m2p = rho + 1 - eta
    Fp = tau*(m1p*Ag - k*m1*Ag*A1/A + m3p*Bg - k*m3*Bg*B1/Bq) - w2*(m2p*Qg - k*m2*Qg*Q1/Q)
    G = (1 - 2*g)*F + s*Fp
    return F, G

def Xab(g, tau, eta, rho, F, s, a, b):
    """X/(S gamma) at (x,y) = (1-a, 1-b), configuration C = R_tau(s) with F = F_R(s)."""
    k = 1 - g; x = 1 - a; y = 1 - b
    Q3 = rho*x*y + a*b; Q2 = Q3 + eta*a*y; Q1 = Q2 + eta*x*b
    out = g*s**(1-2*g)*F*(x*y)**(-k)
    for w, Q, vr, c in ((tau, Q1, rho-eta*eta, 1+rho-2*eta), (1-2*tau, Q2, rho, 1+rho-eta), (tau, Q3, rho, 1+rho)):
        out += w*Q**(g-2)*(k*vr + g*c*Q)
    return out

def Lam(g, tau, eta, rho, dl):
    """Refined cross bound Lambda_x^+(delta) (c_C^+ form), as in cap/verify_p1.py."""
    k = 1 - g; s = 1 - dl
    eB = (rho*s*s)**(-k) - 1 if dl < rho*s else 0
    cC = max(tau*(eta - 2*rho - rho*eB) + (1-2*tau)*(eta - rho), 0)
    beta = 1 + rho - 2*eta - k*eta/(dl + rho/eta) - k*(1-eta)
    E = min((eta*dl/2)**(-k), (rho/4)**(-k))
    return g*cC + tau*(1-k) + (1-2*tau)*(1-eta)*(1-k) + tau*min(beta, E*beta)

def saddle_set(g, tau, eta, rho, zlo, zhi, n=400):
    """log10-grid scan of delta in [10^zlo, 10^zhi]; returns list of (delta, F, G) with G<0 and F>0."""
    out = []
    for i in range(n+1):
        dl = mp.mpf(10)**(zlo + (zhi-zlo)*mp.mpf(i)/n)
        if dl >= 1: continue
        F, G = FG(g, tau, eta, rho, dl)
        if G < 0 and F > 0: out.append((dl, F, G))
    return out

# ---------------- eta-rescaled forms (end eta -> 0):  delta = eta u, rho = eta^2 w, a = eta al, b = eta be -------------
def FGhat(g, tau, eta, w, u):
    """F^ and G^ with F_R = eta^(1-2k) F^ and G_R = eta^(-2k) G^, exactly; analytic in eta in [0, 1]."""
    k = 1 - g; s = 1 - eta*u
    Ah = w*s*s + u*u + 2*s*u; Bh = w*s*s + u*u; Qh = w*s*s + u*u + s*u
    m1 = s - eta*w*s + (1-eta)*u; m3 = u - eta*w*s; m2 = eta*w*s - u - s
    Ahu = -2*eta*w*s + 2*u + 2*s - 2*eta*u; Bhu = -2*eta*w*s + 2*u; Qhu = -2*eta*w*s + 2*u + s - eta*u
    m1u = 1 - 2*eta + eta*eta*w; m3u = 1 + eta*eta*w; m2u = -(1 - eta + eta*eta*w)
    Ag, Bg, Qg = Ah**(-k), Bh**(-k), Qh**(-k)
    F = tau*(m1*Ag + m3*Bg) - (1-2*tau)*m2*Qg
    Fu = (tau*(m1u*Ag - k*m1*Ag*Ahu/Ah + m3u*Bg - k*m3*Bg*Bhu/Bh)
          - (1-2*tau)*(m2u*Qg - k*m2*Qg*Qhu/Qh))
    G = eta*(1-2*g)*F - s*Fu
    return F, G

def Xhat(g, tau, eta, w, Fh, u, al, be):
    """X/(S gamma) = eta^(-2k) Xhat, exactly.  Fh = F^(u) of the configuration."""
    k = 1 - g; s = 1 - eta*u; x = 1 - eta*al; y = 1 - eta*be
    Y3 = w*x*y + al*be; Y2 = Y3 + al*y; Y1 = Y2 + x*be
    out = eta*g*s**(1-2*g)*Fh*(x*y)**(-k)
    for wt, Y, vr, c in ((tau, Y1, w-1, 1+eta*eta*w-2*eta), (1-2*tau, Y2, w, 1+eta*eta*w-eta), (tau, Y3, w, 1+eta*eta*w)):
        out += wt*Y**(-1-k)*(k*vr + g*c*Y)
    return out
