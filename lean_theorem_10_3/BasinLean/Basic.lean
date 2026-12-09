import Mathlib

open Filter
open Set
open scoped Topology

namespace BasinLean

/-- The affine payoff blocks Q1,Q2,Q3 from (2.1). -/
def Q1 (ρ η x y : ℝ) : ℝ := ρ * x * y + (1 - x) * (1 - y) + η * x * (1 - y) + η * (1 - x) * y
def Q2 (ρ η x y : ℝ) : ℝ := ρ * x * y + (1 - x) * (1 - y) + η * (1 - x) * y
def Q3 (ρ η x y : ℝ) : ℝ := ρ * x * y + (1 - x) * (1 - y)

/-- Own-coordinate derivatives of the original payoff blocks (2.1). -/
def dQ1Own (ρ η y : ℝ) : ℝ := (ρ + 1 - 2 * η) * y + η - 1
def dQ2Own (ρ η y : ℝ) : ℝ := (ρ + 1 - η) * y - 1
def dQ3Own (ρ y : ℝ) : ℝ := (ρ + 1) * y - 1

/-- The diagonal values of the three payoff blocks in (2.1). -/
def Q1Diag (ρ η z : ℝ) : ℝ := Q1 ρ η z z
def Q2Diag (ρ η z : ℝ) : ℝ := Q2 ρ η z z
def Q3Diag (ρ η z : ℝ) : ℝ := Q3 ρ η z z

/-- The own-probability derivatives of the blocks, evaluated on the diagonal. -/
def dQ1Diag (ρ η z : ℝ) : ℝ := (ρ + 1 - 2 * η) * z + η - 1
def dQ2Diag (ρ η z : ℝ) : ℝ := (ρ + 1 - η) * z - 1
def dQ3Diag (ρ z : ℝ) : ℝ := (ρ + 1) * z - 1

theorem deriv_Q1_own (ρ η x y : ℝ) :
    deriv (fun u : ℝ => Q1 ρ η u y) x = dQ1Own ρ η y := by
  let a := (1 - y) + η * y
  let b := dQ1Own ρ η y
  have hq : (fun u : ℝ => Q1 ρ η u y) = fun u => a + u * b := by
    funext u
    dsimp [a, b, dQ1Own]
    simp [Q1]
    ring
  rw [hq]
  have hd : HasDerivAt (fun u : ℝ => a + u * b) b x := by
    convert (hasDerivAt_const x a).add ((hasDerivAt_id x).mul_const b) using 1
    · ext u
      simp
    · ring
  exact hd.deriv

theorem deriv_Q2_own (ρ η x y : ℝ) :
    deriv (fun u : ℝ => Q2 ρ η u y) x = dQ2Own ρ η y := by
  let a := (1 - y) + η * y
  let b := dQ2Own ρ η y
  have hq : (fun u : ℝ => Q2 ρ η u y) = fun u => a + u * b := by
    funext u
    dsimp [a, b, dQ2Own]
    simp [Q2]
    ring
  rw [hq]
  have hd : HasDerivAt (fun u : ℝ => a + u * b) b x := by
    convert (hasDerivAt_const x a).add ((hasDerivAt_id x).mul_const b) using 1
    · ext u
      simp
    · ring
  exact hd.deriv

theorem deriv_Q3_own (ρ η x y : ℝ) :
    deriv (fun u : ℝ => Q3 ρ η u y) x = dQ3Own ρ y := by
  let a := 1 - y
  let b := dQ3Own ρ y
  have hq : (fun u : ℝ => Q3 ρ η u y) = fun u => a + u * b := by
    funext u
    dsimp [a, b, dQ3Own]
    simp [Q3]
    ring
  rw [hq]
  have hd : HasDerivAt (fun u : ℝ => a + u * b) b x := by
    convert (hasDerivAt_const x a).add ((hasDerivAt_id x).mul_const b) using 1
    · ext u
      simp
    · ring
  exact hd.deriv

theorem deriv_dQ1Own (ρ η y : ℝ) :
    deriv (fun u : ℝ => dQ1Own ρ η u) y = ρ + 1 - 2 * η := by
  have hfun : (fun u : ℝ => dQ1Own ρ η u) =
      fun u => (ρ + 1 - 2 * η) * u + (η - 1) := by
    funext u
    simp [dQ1Own]
    ring
  rw [hfun]
  have h := ((hasDerivAt_id y).const_mul (ρ + 1 - 2 * η)).add
    (hasDerivAt_const y (η - 1))
  simpa using h.deriv

theorem deriv_dQ2Own (ρ η y : ℝ) :
    deriv (fun u : ℝ => dQ2Own ρ η u) y = ρ + 1 - η := by
  have hfun : (fun u : ℝ => dQ2Own ρ η u) =
      fun u => (ρ + 1 - η) * u - 1 := by
    funext u
    simp [dQ2Own]
  rw [hfun]
  have h := ((hasDerivAt_id y).const_mul (ρ + 1 - η)).add
    (hasDerivAt_const y (-1 : ℝ))
  simpa using h.deriv

theorem deriv_dQ3Own (ρ y : ℝ) :
    deriv (fun u : ℝ => dQ3Own ρ u) y = ρ + 1 := by
  have hfun : (fun u : ℝ => dQ3Own ρ u) =
      fun u => (ρ + 1) * u - 1 := by
    funext u
    simp [dQ3Own]
  rw [hfun]
  have h := ((hasDerivAt_id y).const_mul (ρ + 1)).add
    (hasDerivAt_const y (-1 : ℝ))
  simpa using h.deriv

theorem deriv_Q1_partner (ρ η x y : ℝ) :
    deriv (fun u : ℝ => Q1 ρ η x u) y =
      (ρ + 1 - 2 * η) * x + η - 1 := by
  have hq : (fun u : ℝ => Q1 ρ η x u) =
      fun u => (1 - x) + η * x + u * ((ρ + 1 - 2 * η) * x + η - 1) := by
    funext u
    unfold Q1
    ring
  rw [hq]
  have h := (hasDerivAt_const y ((1 - x) + η * x)).add
    ((hasDerivAt_id y).mul_const ((ρ + 1 - 2 * η) * x + η - 1))
  convert h.deriv using 1 <;> simp

theorem deriv_Q2_partner (ρ η x y : ℝ) :
    deriv (fun u : ℝ => Q2 ρ η x u) y =
      (ρ + 1 - η) * x + η - 1 := by
  have hq : (fun u : ℝ => Q2 ρ η x u) =
      fun u => (1 - x) + u * ((ρ + 1 - η) * x + η - 1) := by
    funext u
    unfold Q2
    ring
  rw [hq]
  have h := (hasDerivAt_const y (1 - x)).add
    ((hasDerivAt_id y).mul_const ((ρ + 1 - η) * x + η - 1))
  convert h.deriv using 1 <;> simp

theorem deriv_Q3_partner (ρ η x y : ℝ) :
    deriv (fun u : ℝ => Q3 ρ η x u) y =
      (ρ + 1) * x - 1 := by
  have hq : (fun u : ℝ => Q3 ρ η x u) =
      fun u => (1 - x) + u * ((ρ + 1) * x - 1) := by
    funext u
    unfold Q3
    ring
  rw [hq]
  have h := (hasDerivAt_const y (1 - x)).add
    ((hasDerivAt_id y).mul_const ((ρ + 1) * x - 1))
  convert h.deriv using 1 <;> simp

def comparisonTheta1 (η : ℝ) : ℝ := 1 - η
def comparisonTheta2 (_η : ℝ) : ℝ := 1
def comparisonTheta3 (_η : ℝ) : ℝ := 1

def comparisonShift1 (x y : ℝ) : ℝ := y - x
def comparisonShift2 (η x y : ℝ) : ℝ := (1 - η) * y - x
def comparisonShift3 (x y : ℝ) : ℝ := y - x

theorem deriv_Q1Own_sub_partner_identity (ρ η x y : ℝ) :
    dQ1Own ρ η y - y * deriv (fun u : ℝ => dQ1Own ρ η u) y =
      -comparisonTheta1 η := by
  rw [deriv_dQ1Own]
  simp [dQ1Own, comparisonTheta1]
  ring

theorem deriv_Q2Own_sub_partner_identity (ρ η x y : ℝ) :
    dQ2Own ρ η y - y * deriv (fun u : ℝ => dQ2Own ρ η u) y =
      -comparisonTheta2 η := by
  rw [deriv_dQ2Own]
  simp [dQ2Own, comparisonTheta2]
  ring

theorem deriv_Q3Own_sub_partner_identity (ρ η x y : ℝ) :
    dQ3Own ρ y - y * deriv (fun u : ℝ => dQ3Own ρ u) y =
      -comparisonTheta3 η := by
  rw [deriv_dQ3Own]
  simp [dQ3Own, comparisonTheta3]
  ring

theorem Q1_cross_identity (ρ η x y : ℝ) :
    x * dQ1Own ρ η y - y * deriv (fun u : ℝ => Q1 ρ η x u) y =
      comparisonTheta1 η * comparisonShift1 x y := by
  rw [deriv_Q1_partner]
  simp [dQ1Own, comparisonTheta1, comparisonShift1]
  ring

theorem Q2_cross_identity (ρ η x y : ℝ) :
    x * dQ2Own ρ η y - y * deriv (fun u : ℝ => Q2 ρ η x u) y =
      comparisonTheta2 η * comparisonShift2 η x y := by
  rw [deriv_Q2_partner]
  simp [dQ2Own, comparisonTheta2, comparisonShift2]
  ring

theorem Q3_cross_identity (ρ η x y : ℝ) :
    x * dQ3Own ρ y - y * deriv (fun u : ℝ => Q3 ρ η x u) y =
      comparisonTheta3 η * comparisonShift3 x y := by
  rw [deriv_Q3_partner]
  simp [dQ3Own, comparisonTheta3, comparisonShift3]
  ring

def Q1Sharp (ρ η x y : ℝ) : ℝ :=
  Q1 ρ η x y + dQ1Own ρ η y * comparisonShift1 x y

def Q2Sharp (ρ η x y : ℝ) : ℝ :=
  Q2 ρ η x y + dQ2Own ρ η y * comparisonShift2 η x y

def Q3Sharp (ρ η x y : ℝ) : ℝ :=
  Q3 ρ η x y + dQ3Own ρ y * comparisonShift3 x y

theorem Q1_affine_first (ρ η x y t : ℝ) :
    Q1 ρ η (x + t) y = Q1 ρ η x y + dQ1Own ρ η y * t := by
  unfold Q1 dQ1Own
  ring

theorem Q2_affine_first (ρ η x y t : ℝ) :
    Q2 ρ η (x + t) y = Q2 ρ η x y + dQ2Own ρ η y * t := by
  unfold Q2 dQ2Own
  ring

theorem Q3_affine_first (ρ η x y t : ℝ) :
    Q3 ρ η (x + t) y = Q3 ρ η x y + dQ3Own ρ y * t := by
  unfold Q3 dQ3Own
  ring

theorem Q1Sharp_eq_shifted (ρ η x y : ℝ) :
    Q1Sharp ρ η x y =
      Q1 ρ η (x + comparisonShift1 x y) y := by
  unfold Q1Sharp
  rw [← Q1_affine_first ρ η x y (comparisonShift1 x y)]

theorem Q2Sharp_eq_shifted (ρ η x y : ℝ) :
    Q2Sharp ρ η x y =
      Q2 ρ η (x + comparisonShift2 η x y) y := by
  unfold Q2Sharp
  rw [← Q2_affine_first ρ η x y (comparisonShift2 η x y)]

theorem Q3Sharp_eq_shifted (ρ η x y : ℝ) :
    Q3Sharp ρ η x y =
      Q3 ρ η (x + comparisonShift3 x y) y := by
  unfold Q3Sharp
  rw [← Q3_affine_first ρ η x y (comparisonShift3 x y)]

theorem Q1_unit_interval (ρ η x y : ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ Q1 ρ η x y ∧ Q1 ρ η x y ≤ 1 := by
  have hxy : 0 ≤ x * y := mul_nonneg hx hy
  have hxy1 : x * y ≤ 1 := by
    calc
      x * y ≤ 1 * y := mul_le_mul_of_nonneg_right hx1 hy
      _ = y := one_mul y
      _ ≤ 1 := hy1
  have hx1y : 0 ≤ x * (1 - y) := mul_nonneg hx (by linarith)
  have h1xy : 0 ≤ (1 - x) * y := mul_nonneg (by linarith) hy
  have h1x1y : 0 ≤ (1 - x) * (1 - y) :=
    mul_nonneg (by linarith) (by linarith)
  have hsum : x * y + (1 - x) * (1 - y) +
      x * (1 - y) + (1 - x) * y = 1 := by ring
  constructor
  · unfold Q1
    positivity
  · have hρterm : ρ * (x * y) ≤ x * y :=
    (mul_le_mul_of_nonneg_right hρ1 hxy).trans_eq (one_mul _)
    have hηterm₁ : η * (x * (1 - y)) ≤ x * (1 - y) :=
    (mul_le_mul_of_nonneg_right hη1 hx1y).trans_eq (one_mul _)
    have hηterm₂ : η * ((1 - x) * y) ≤ (1 - x) * y :=
    (mul_le_mul_of_nonneg_right hη1 h1xy).trans_eq (one_mul _)
    unfold Q1
    nlinarith

theorem Q2_unit_interval (ρ η x y : ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ Q2 ρ η x y ∧ Q2 ρ η x y ≤ 1 := by
  have hxy : 0 ≤ x * y := mul_nonneg hx hy
  have hx1y : 0 ≤ (1 - x) * y := mul_nonneg (by linarith) hy
  constructor
  · unfold Q2
    positivity
  · have hρterm : ρ * (x * y) ≤ x * y :=
    (mul_le_mul_of_nonneg_right hρ1 hxy).trans_eq (one_mul _)
    have hηterm : η * ((1 - x) * y) ≤ (1 - x) * y :=
    (mul_le_mul_of_nonneg_right hη1 hx1y).trans_eq (one_mul _)
    have hbound : x * y + (1 - x) * (1 - y) +
        (1 - x) * y ≤ 1 := by nlinarith
    unfold Q2
    nlinarith

theorem Q3_unit_interval (ρ η x y : ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ Q3 ρ η x y ∧ Q3 ρ η x y ≤ 1 := by
  have hxy : 0 ≤ x * y := mul_nonneg hx hy
  have hρterm : ρ * (x * y) ≤ x * y :=
    (mul_le_mul_of_nonneg_right hρ1 hxy).trans_eq (one_mul _)
  constructor
  · unfold Q3
    positivity
  · have hbound : x * y + (1 - x) * (1 - y) ≤ 1 := by nlinarith
    unfold Q3
    nlinarith

theorem Q1Sharp_unit_interval (ρ η x y : ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ Q1Sharp ρ η x y ∧ Q1Sharp ρ η x y ≤ 1 := by
  rw [Q1Sharp_eq_shifted]
  have hshift : x + comparisonShift1 x y = y := by
    simp [comparisonShift1]
  rw [hshift]
  exact Q1_unit_interval ρ η y y hρ hρ1 hη hη1 hy hy1 hy hy1

theorem Q2Sharp_unit_interval (ρ η x y : ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ Q2Sharp ρ η x y ∧ Q2Sharp ρ η x y ≤ 1 := by
  rw [Q2Sharp_eq_shifted]
  have hshift : 0 ≤ (1 - η) * y ∧ (1 - η) * y ≤ 1 := by
    constructor
    · exact mul_nonneg (by linarith) hy
    · exact mul_le_one₀ (by linarith) hy hy1
  have hx' : x + comparisonShift2 η x y = (1 - η) * y := by
    simp [comparisonShift2]
  rw [hx']
  exact Q2_unit_interval ρ η ((1 - η) * y) y hρ hρ1 hη hη1
    hshift.1 hshift.2 hy hy1

theorem Q3Sharp_unit_interval (ρ η x y : ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ Q3Sharp ρ η x y ∧ Q3Sharp ρ η x y ≤ 1 := by
  rw [Q3Sharp_eq_shifted]
  have hshift : x + comparisonShift3 x y = y := by
    simp [comparisonShift3]
  rw [hshift]
  exact Q3_unit_interval ρ η y y hρ hρ1 hy hy1 hy hy1

def comparisonA1 (τ : ℝ) : ℝ := τ
def comparisonA2 (τ : ℝ) : ℝ := 1 - 2 * τ
def comparisonA3 (τ : ℝ) : ℝ := τ

theorem comparison_coefficients_nonneg (τ η : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    0 ≤ comparisonA1 τ * comparisonTheta1 η ∧
      0 ≤ comparisonA2 τ * comparisonTheta2 η ∧
      0 ≤ comparisonA3 τ * comparisonTheta3 η := by
  constructor
  · exact mul_nonneg hτ (by dsimp [comparisonTheta1]; linarith)
  constructor
  · dsimp [comparisonA2, comparisonTheta2]
    nlinarith
  · exact mul_nonneg hτ (by simp [comparisonTheta3])

theorem comparison_coefficients_sum (τ η : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    comparisonA1 τ * comparisonTheta1 η +
        comparisonA2 τ * comparisonTheta2 η +
        comparisonA3 τ * comparisonTheta3 η = 1 - τ * η ∧
      0 < 1 - τ * η := by
  have hτη_nonneg : 0 ≤ τ * η := mul_nonneg hτ hη
  have hτη_leτ : τ * η ≤ τ := by
    nlinarith [mul_le_mul_of_nonneg_left hη1 hτ]
  constructor
  · simp [comparisonA1, comparisonA2, comparisonA3,
      comparisonTheta1, comparisonTheta2, comparisonTheta3]
    ring
  · nlinarith

theorem deriv_Q1_first (ρ η z : ℝ) :
    deriv (fun x : ℝ => Q1 ρ η x z) z = dQ1Diag ρ η z := by
  let a := (1 - z) + η * z
  let b := dQ1Diag ρ η z
  have hq : (fun x : ℝ => Q1 ρ η x z) = fun x => a + x * b := by
    funext x
    dsimp [a, b, dQ1Diag]
    simp [Q1]
    ring
  rw [hq]
  have hd : HasDerivAt (fun x : ℝ => a + x * b) b z := by
    convert (hasDerivAt_const z a).add ((hasDerivAt_id z).mul_const b) using 1
    · ext x
      simp
    · ring
  exact hd.deriv

theorem deriv_Q2_first (ρ η z : ℝ) :
    deriv (fun x : ℝ => Q2 ρ η x z) z = dQ2Diag ρ η z := by
  let a := (1 - z) + η * z
  let b := dQ2Diag ρ η z
  have hq : (fun x : ℝ => Q2 ρ η x z) = fun x => a + x * b := by
    funext x
    dsimp [a, b, dQ2Diag]
    simp [Q2]
    ring
  rw [hq]
  have hd : HasDerivAt (fun x : ℝ => a + x * b) b z := by
    convert (hasDerivAt_const z a).add ((hasDerivAt_id z).mul_const b) using 1
    · ext x
      simp
    · ring
  exact hd.deriv

theorem deriv_Q3_first (ρ η z : ℝ) :
    deriv (fun x : ℝ => Q3 ρ η x z) z = dQ3Diag ρ z := by
  let a := 1 - z
  let b := dQ3Diag ρ z
  have hq : (fun x : ℝ => Q3 ρ η x z) = fun x => a + x * b := by
    funext x
    dsimp [a, b, dQ3Diag]
    simp [Q3]
    ring
  rw [hq]
  have hd : HasDerivAt (fun x : ℝ => a + x * b) b z := by
    convert (hasDerivAt_const z a).add ((hasDerivAt_id z).mul_const b) using 1
    · ext x
      simp
    · ring
  exact hd.deriv

/-- The derivative contribution from the three weighted payoff blocks in
(2.2), using the exact own-coordinate derivatives of (2.1). -/
noncomputable def modelPayoffSlope (τ ρ η γ x y : ℝ) : ℝ :=
  τ * Real.rpow (Q1 ρ η x y) (γ - 1) * dQ1Own ρ η y +
    (1 - 2 * τ) * Real.rpow (Q2 ρ η x y) (γ - 1) * dQ2Own ρ η y +
    τ * Real.rpow (Q3 ρ η x y) (γ - 1) * dQ3Own ρ y

/-- Exact definition (2.6) of R_tau for power weighting. We use `Real.rpow`
because the manuscript allows every real exponent `0 < gamma <= 1`. -/
noncomputable def Rtau (τ ρ η γ z : ℝ) : ℝ :=
  -((Real.rpow z (1 - 2 * γ)) / Real.rpow ρ γ) *
    modelPayoffSlope τ ρ η γ z z

/-- Power-weighted diagonal direction coefficient from (2.5). -/
noncomputable def Gamma (ρ γ z : ℝ) : ℝ :=
  γ * Real.rpow ρ γ * Real.rpow z (2 * γ)

/-- Risk coefficient in terms of primitive payoffs, equation (2.3):
`C = (G - S - λ L ((1 - ρ)/ρ)^γ) / S`. -/
noncomputable def primitiveC (G S L lossAversion ρ γ : ℝ) : ℝ :=
  ((G - S) - lossAversion * L * Real.rpow ((1 - ρ) / ρ) γ) / S

/-- The normalized value `J/S` in (2.2), after substituting the power
weighting and the risk coefficient `C` from (2.3). -/
noncomputable def modelValueNormalized
    (τ ρ η γ C x y : ℝ) : ℝ :=
  τ * Real.rpow (Q1 ρ η x y) γ +
    (1 - 2 * τ) * Real.rpow (Q2 ρ η x y) γ +
    τ * Real.rpow (Q3 ρ η x y) γ +
    C * Real.rpow ρ γ * Real.rpow (x * y) γ

/-- The power-weighted own-probability incentive `g = S⁻¹ ∂ₓJ` from
(2.2)--(2.4), with the primitive risk term expressed using the coefficient
`C` in (2.3). -/
noncomputable def modelIncentive (τ ρ η γ C x y : ℝ) : ℝ :=
  γ * modelPayoffSlope τ ρ η γ x y +
  C * γ * Real.rpow ρ γ * Real.rpow (x * y) (γ - 1) * y

/-- The exact planar probability vector field from manuscript equation
(2.4), with the own probability in the first argument of `modelIncentive`. -/
noncomputable def planarVectorField
    (S τ ρ η γ C x y : ℝ) : ℝ × ℝ :=
  (S * x ^ 2 * (1 - x) ^ 2 * modelIncentive τ ρ η γ C x y,
    S * y ^ 2 * (1 - y) ^ 2 * modelIncentive τ ρ η γ C y x)

/-- The diagonal direction function from (2.5), using (2.5)--(2.6). -/
noncomputable def diagonalDirection (τ ρ η γ C z : ℝ) : ℝ :=
  Gamma ρ γ z * (C - Rtau τ ρ η γ z)

theorem planarVectorField_fst
    (S τ ρ η γ C x y : ℝ) :
    (planarVectorField S τ ρ η γ C x y).1 =
      S * x ^ 2 * (1 - x) ^ 2 * modelIncentive τ ρ η γ C x y := rfl

theorem planarVectorField_snd
    (S τ ρ η γ C x y : ℝ) :
    (planarVectorField S τ ρ η γ C x y).2 =
      S * y ^ 2 * (1 - y) ^ 2 * modelIncentive τ ρ η γ C y x := rfl

private theorem rpow_square_mul (z γ : ℝ) (hz : 0 < z) :
    z * Real.rpow (z * z) (γ - 1) * z = Real.rpow z (2 * γ) := by
  have hzsq : z * z = Real.rpow z (2 : ℝ) := by
    calc
      z * z = z ^ 2 := by ring
      _ = Real.rpow z (2 : ℝ) := (Real.rpow_natCast z 2).symm
  have hpow : Real.rpow (z * z) (γ - 1) =
      Real.rpow z (2 * (γ - 1)) := by
    calc
      Real.rpow (z * z) (γ - 1) =
          Real.rpow (Real.rpow z 2) (γ - 1) := by rw [hzsq]
      _ = Real.rpow z (2 * (γ - 1)) :=
        (Real.rpow_mul hz.le 2 (γ - 1)).symm
  calc
    z * Real.rpow (z * z) (γ - 1) * z =
        Real.rpow z 2 * Real.rpow z (2 * (γ - 1)) := by
          rw [hpow, ← hzsq]
          ring
    _ = Real.rpow z (2 + 2 * (γ - 1)) :=
      (Real.rpow_add hz 2 (2 * (γ - 1))).symm
    _ = Real.rpow z (2 * γ) := by congr 1 <;> ring

private theorem diagonal_algebra (P C ρ γ z : ℝ)
    (hρ : 0 < ρ) (hz : 0 < z) :
    z * (γ * P + C * γ * Real.rpow ρ γ *
        Real.rpow (z * z) (γ - 1) * z) =
      γ * Real.rpow ρ γ * Real.rpow z (2 * γ) *
        (C + (Real.rpow z (1 - 2 * γ) / Real.rpow ρ γ) * P) := by
  have hρpow : Real.rpow ρ γ ≠ 0 :=
    (Real.rpow_pos_of_pos hρ γ).ne'
  have hprod :
      Real.rpow z (2 * γ) * Real.rpow z (1 - 2 * γ) = z := by
    calc
      Real.rpow z (2 * γ) * Real.rpow z (1 - 2 * γ) =
          Real.rpow z (2 * γ + (1 - 2 * γ)) :=
        (Real.rpow_add hz (2 * γ) (1 - 2 * γ)).symm
      _ = z := by
        rw [show 2 * γ + (1 - 2 * γ) = 1 by ring]
        exact Real.rpow_one z
  have hrisk := rpow_square_mul z γ hz
  have hpayoff :
      z * (γ * P) =
        γ * Real.rpow ρ γ * Real.rpow z (2 * γ) *
          (Real.rpow z (1 - 2 * γ) / Real.rpow ρ γ) * P := by
    calc
      z * (γ * P) =
          γ * P * (Real.rpow z (2 * γ) * Real.rpow z (1 - 2 * γ)) := by
            rw [hprod]
            ring
      _ = γ * Real.rpow ρ γ * Real.rpow z (2 * γ) *
          (Real.rpow z (1 - 2 * γ) / Real.rpow ρ γ) * P := by
            field_simp [hρpow]
  calc
    z * (γ * P + C * γ * Real.rpow ρ γ *
        Real.rpow (z * z) (γ - 1) * z) =
      z * (γ * P) + z * (C * γ * Real.rpow ρ γ *
        Real.rpow (z * z) (γ - 1) * z) := by ring
    _ = γ * Real.rpow ρ γ * Real.rpow z (2 * γ) *
          (Real.rpow z (1 - 2 * γ) / Real.rpow ρ γ) * P +
        C * γ * Real.rpow ρ γ * Real.rpow z (2 * γ) := by
          rw [hpayoff]
          rw [show z * (C * γ * Real.rpow ρ γ *
              Real.rpow (z * z) (γ - 1) * z) =
            C * γ * Real.rpow ρ γ *
              (z * Real.rpow (z * z) (γ - 1) * z) by ring]
          rw [hrisk]
    _ = γ * Real.rpow ρ γ * Real.rpow z (2 * γ) *
          (C + (Real.rpow z (1 - 2 * γ) / Real.rpow ρ γ) * P) := by ring

/-- The manuscript identity `D(z)=z g(z,z)=Γ(z)(C-Rτ(z))`, with
`modelIncentive` denoting the actual incentive `g`. -/
theorem modelIncentive_diagonal_direction (τ ρ η γ C z : ℝ)
    (hρ : 0 < ρ) (hz : 0 < z) :
    z * modelIncentive τ ρ η γ C z z =
      diagonalDirection τ ρ η γ C z := by
  unfold modelIncentive diagonalDirection Gamma Rtau
  simpa [sub_eq_add_neg, neg_mul] using
    diagonal_algebra (modelPayoffSlope τ ρ η γ z z) C ρ γ z hρ hz

/-- Since `modelIncentive` is the manuscript's `g`, the unscaled incentive
on the diagonal is `D(z)/z`; the manuscript identity applies to `z*g`. -/
theorem modelIncentive_diagonal_value (τ ρ η γ C z : ℝ)
    (hρ : 0 < ρ) (hz : 0 < z) :
    modelIncentive τ ρ η γ C z z =
      diagonalDirection τ ρ η γ C z / z := by
  calc
    modelIncentive τ ρ η γ C z z =
        (z * modelIncentive τ ρ η γ C z z) / z := by
          field_simp [ne_of_gt hz]
    _ = diagonalDirection τ ρ η γ C z / z := by
          rw [modelIncentive_diagonal_direction τ ρ η γ C z hρ hz]

/-- Moving the primitive risk coefficient from `C*` to `C* + epsilon`
adds exactly `epsilon * Gamma`, as in Section 10.2. -/
theorem diagonalDirection_perturbation (τ ρ η γ Cstar eps z : ℝ) :
    diagonalDirection τ ρ η γ (Cstar + eps) z =
      diagonalDirection τ ρ η γ Cstar z + eps * Gamma ρ γ z := by
  simp [diagonalDirection]
  ring

/-- Positivity of the third diagonal payoff block on the interior domain. -/
theorem Q3Diag_pos (ρ η z : ℝ) (hρ : 0 < ρ) (hz : 0 < z) :
    0 < Q3Diag ρ η z := by
  unfold Q3Diag Q3
  have hterm : 0 < ρ * z * z := by positivity
  have hsquare : 0 ≤ (1 - z) * (1 - z) := by
    nlinarith [sq_nonneg (1 - z)]
  linarith

/-- The mismatch increments in the original payoff blocks are nonnegative
under the manuscript's `eta >= 0` condition, including `eta = 0`. -/
theorem Q2Diag_pos (ρ η z : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hz : 0 < z) (hz1 : z < 1) :
    0 < Q2Diag ρ η z := by
  unfold Q2Diag Q2
  have hbase : 0 < ρ * z * z := by positivity
  have hsquare : 0 ≤ (1 - z) * (1 - z) := by
    nlinarith [sq_nonneg (1 - z)]
  have hincrement : 0 ≤ η * (1 - z) * z := by
    positivity
  linarith

/-- Positivity of the first payoff block also allows the endpoint
`eta = 0`; no strict sharing assumption is needed. -/
theorem Q1Diag_pos (ρ η z : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hz : 0 < z) (hz1 : z < 1) :
    0 < Q1Diag ρ η z := by
  unfold Q1Diag Q1
  have hbase : 0 < ρ * z * z := by positivity
  have hsquare : 0 ≤ (1 - z) * (1 - z) := by
    nlinarith [sq_nonneg (1 - z)]
  have hincrement₁ : 0 ≤ η * (1 - z) * z := by positivity
  have hincrement₂ : 0 ≤ η * z * (1 - z) := by positivity
  linarith

theorem Q1_pos (ρ η x y : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    0 < Q1 ρ η x y := by
  unfold Q1
  positivity

theorem Q2_pos (ρ η x y : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    0 < Q2 ρ η x y := by
  unfold Q2
  positivity

theorem Q3_pos (ρ η x y : ℝ) (hρ : 0 < ρ)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    0 < Q3 ρ η x y := by
  unfold Q3
  positivity

theorem Q1_pos_y_le_one (ρ η x y : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y ≤ 1) :
    0 < Q1 ρ η x y := by
  by_cases hyEq : y = 1
  · subst y
    unfold Q1
    positivity
  · exact Q1_pos ρ η x y hρ hη hx hx1 hy (lt_of_le_of_ne hy1 hyEq)

theorem Q2_pos_y_le_one (ρ η x y : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y ≤ 1) :
    0 < Q2 ρ η x y := by
  by_cases hyEq : y = 1
  · subst y
    unfold Q2
    positivity
  · exact Q2_pos ρ η x y hρ hη hx hx1 hy (lt_of_le_of_ne hy1 hyEq)

theorem Q3_pos_y_le_one (ρ η x y : ℝ) (hρ : 0 < ρ)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y ≤ 1) :
    0 < Q3 ρ η x y := by
  by_cases hyEq : y = 1
  · subst y
    unfold Q3
    positivity
  · exact Q3_pos ρ η x y hρ hx hx1 hy (lt_of_le_of_ne hy1 hyEq)

private theorem hasDerivAt_Q1_own (ρ η x y : ℝ) :
    HasDerivAt (fun u : ℝ => Q1 ρ η u y) (dQ1Own ρ η y) x := by
  let a := (1 - y) + η * y
  let b := dQ1Own ρ η y
  have hq : (fun u : ℝ => Q1 ρ η u y) = fun u => a + u * b := by
    funext u
    dsimp [a, b, dQ1Own]
    simp [Q1]
    ring
  rw [hq]
  have hd : HasDerivAt (fun u : ℝ => a + u * b) b x := by
    convert (hasDerivAt_const x a).add ((hasDerivAt_id x).mul_const b) using 1
    · ext u
      simp
    · ring
  exact hd

private theorem hasDerivAt_Q2_own (ρ η x y : ℝ) :
    HasDerivAt (fun u : ℝ => Q2 ρ η u y) (dQ2Own ρ η y) x := by
  let a := (1 - y) + η * y
  let b := dQ2Own ρ η y
  have hq : (fun u : ℝ => Q2 ρ η u y) = fun u => a + u * b := by
    funext u
    dsimp [a, b, dQ2Own]
    simp [Q2]
    ring
  rw [hq]
  have hd : HasDerivAt (fun u : ℝ => a + u * b) b x := by
    convert (hasDerivAt_const x a).add ((hasDerivAt_id x).mul_const b) using 1
    · ext u
      simp
    · ring
  exact hd

private theorem hasDerivAt_Q3_own (ρ η x y : ℝ) :
    HasDerivAt (fun u : ℝ => Q3 ρ η u y) (dQ3Own ρ y) x := by
  let a := 1 - y
  let b := dQ3Own ρ y
  have hq : (fun u : ℝ => Q3 ρ η u y) = fun u => a + u * b := by
    funext u
    dsimp [a, b, dQ3Own]
    simp [Q3]
    ring
  rw [hq]
  have hd : HasDerivAt (fun u : ℝ => a + u * b) b x := by
    convert (hasDerivAt_const x a).add ((hasDerivAt_id x).mul_const b) using 1
    · ext u
      simp
    · ring
  exact hd

set_option maxHeartbeats 1000000
/-- Differentiating the normalized manuscript value (2.2) with power
weighting gives the explicit incentive formula used in (2.4). -/
theorem modelIncentive_eq_normalized_value_deriv
    (τ ρ η γ C x y : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    modelIncentive τ ρ η γ C x y =
      deriv (fun u : ℝ => modelValueNormalized τ ρ η γ C u y) x := by
  have hq1pos := Q1_pos ρ η x y hρ hη hx hx1 hy hy1
  have hq2pos := Q2_pos ρ η x y hρ hη hx hx1 hy hy1
  have hq3pos := Q3_pos ρ η x y hρ hx hx1 hy hy1
  have hq1 : HasDerivAt (fun u : ℝ => Q1 ρ η u y)
      (dQ1Own ρ η y) x := hasDerivAt_Q1_own ρ η x y
  have hq2 : HasDerivAt (fun u : ℝ => Q2 ρ η u y)
      (dQ2Own ρ η y) x := hasDerivAt_Q2_own ρ η x y
  have hq3 : HasDerivAt (fun u : ℝ => Q3 ρ η u y)
      (dQ3Own ρ y) x := hasDerivAt_Q3_own ρ η x y
  have hpow1 := (Real.hasDerivAt_rpow_const
    (x := Q1 ρ η x y) (p := γ) (Or.inl hq1pos.ne')).comp x hq1
  have hpow2 := (Real.hasDerivAt_rpow_const
    (x := Q2 ρ η x y) (p := γ) (Or.inl hq2pos.ne')).comp x hq2
  have hpow3 := (Real.hasDerivAt_rpow_const
    (x := Q3 ρ η x y) (p := γ) (Or.inl hq3pos.ne')).comp x hq3
  have hxy : HasDerivAt (fun u : ℝ => u * y) y x := by
    simpa using (hasDerivAt_id x).mul_const y
  have hpowxy := (Real.hasDerivAt_rpow_const
    (x := x * y) (p := γ) (Or.inl (mul_ne_zero hx.ne' hy.ne'))).comp x hxy
  have hsum : HasDerivAt
      (fun u : ℝ =>
        τ * Real.rpow (Q1 ρ η u y) γ +
          (1 - 2 * τ) * Real.rpow (Q2 ρ η u y) γ +
          τ * Real.rpow (Q3 ρ η u y) γ +
          C * Real.rpow ρ γ * Real.rpow (u * y) γ)
      (τ * (γ * Real.rpow (Q1 ρ η x y) (γ - 1) * dQ1Own ρ η y) +
        (1 - 2 * τ) * (γ * Real.rpow (Q2 ρ η x y) (γ - 1) * dQ2Own ρ η y) +
        τ * (γ * Real.rpow (Q3 ρ η x y) (γ - 1) * dQ3Own ρ y) +
        (C * Real.rpow ρ γ) *
          (γ * Real.rpow (x * y) (γ - 1) * y)) x := by
    have h₁ := hpow1.const_mul τ
    have h₂ := hpow2.const_mul (1 - 2 * τ)
    have h₃ := hpow3.const_mul τ
    have h₄ := (hpowxy.const_mul (C * Real.rpow ρ γ))
    have hadd₁ := h₁.add h₂
    have hadd₂ := hadd₁.add h₃
    have hadd₃ := hadd₂.add h₄
    convert hadd₃ using 1
    · ext u
      rfl
  have hderiv := hsum.deriv
  calc
    modelIncentive τ ρ η γ C x y =
        τ * (γ * Real.rpow (Q1 ρ η x y) (γ - 1) * dQ1Own ρ η y) +
          (1 - 2 * τ) *
            (γ * Real.rpow (Q2 ρ η x y) (γ - 1) * dQ2Own ρ η y) +
          τ * (γ * Real.rpow (Q3 ρ η x y) (γ - 1) * dQ3Own ρ y) +
          (C * Real.rpow ρ γ) *
            (γ * Real.rpow (x * y) (γ - 1) * y) := by
          unfold modelIncentive modelPayoffSlope
          ring
    _ = deriv (fun u : ℝ =>
          τ * Real.rpow (Q1 ρ η u y) γ +
            (1 - 2 * τ) * Real.rpow (Q2 ρ η u y) γ +
            τ * Real.rpow (Q3 ρ η u y) γ +
            C * Real.rpow ρ γ * Real.rpow (u * y) γ) x :=
          hderiv.symm
    _ = deriv (fun u : ℝ => modelValueNormalized τ ρ η γ C u y) x := by
          rfl
set_option maxHeartbeats 200000

/-- The manuscript's power weighting `w(q)=q^gamma`. -/
noncomputable def powerWeight (γ q : ℝ) : ℝ := q ^ γ

/-- The two differential expressions in the manuscript's `(Ls)` condition. -/
noncomputable def powerWeightL₁ (γ q : ℝ) : ℝ :=
  deriv (fun u : ℝ => u * deriv (fun v => powerWeight γ v) u) q

noncomputable def powerWeightL₂ (γ q : ℝ) : ℝ :=
  deriv (fun u : ℝ => (1 - u) * deriv (fun v => powerWeight γ v) u) q

/-- The exact regularity and sign condition `(Ls)` used in Lemma 10.1. -/
def LsCondition (w : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 3 w (Ioo 0 1) ∧
    ∀ q ∈ Ioo 0 1,
      0 < deriv (fun u : ℝ => u * deriv w u) q ∧
        deriv (fun u : ℝ => (1 - u) * deriv w u) q < 0

private theorem rpow_mul_sub_two (q γ : ℝ) (hq : 0 < q) :
    q * Real.rpow q (γ - 2) = Real.rpow q (γ - 1) := by
  calc
    q * Real.rpow q (γ - 2) = Real.rpow q (γ - 2) * q := by ring
    _ = Real.rpow q ((γ - 2) + 1) :=
      (Real.rpow_add_one hq.ne' (γ - 2)).symm
    _ = Real.rpow q (γ - 1) := by congr 1 <;> ring

private theorem rpow_mul_sub_one (q γ : ℝ) (hq : 0 < q) :
    q * Real.rpow q (γ - 1) = Real.rpow q γ := by
  calc
    q * Real.rpow q (γ - 1) = Real.rpow q (γ - 1) * q := by ring
    _ = Real.rpow q ((γ - 1) + 1) :=
      (Real.rpow_add_one hq.ne' (γ - 1)).symm
    _ = Real.rpow q γ := by congr 1 <;> ring

theorem powerWeightL₁_formula (γ q : ℝ) (hq : 0 < q) :
    powerWeightL₁ γ q = γ ^ 2 * Real.rpow q (γ - 1) := by
  have hderivFun :
      (fun x : ℝ => deriv (fun y => powerWeight γ y) x) =
        fun x => γ * Real.rpow x (γ - 1) := by
    funext x
    change deriv (fun y : ℝ => y ^ γ) x = γ * x ^ (γ - 1)
    exact Real.deriv_rpow_const x γ
  have hfun :
      (fun x : ℝ => x * deriv (fun y => powerWeight γ y) x) =
        fun x => x * (γ * Real.rpow x (γ - 1)) := by
    funext x
    exact congrArg (fun t : ℝ => x * t) (congrFun hderivFun x)
  have hpow := Real.hasDerivAt_rpow_const
    (x := q) (p := γ - 1) (Or.inl hq.ne')
  have hprod := (hasDerivAt_id q).mul (hpow.const_mul γ)
  have hAt : HasDerivAt
      (fun x : ℝ => x * deriv (fun y => powerWeight γ y) x)
      (1 * (γ * Real.rpow q (γ - 1)) +
        q * (γ * ((γ - 1) * Real.rpow q (γ - 1 - 1)))) q := by
    exact hprod.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => congrFun hfun x)
  rw [powerWeightL₁, hAt.deriv]
  have hexp : γ - 1 - 1 = γ - 2 := by ring
  have hmul := rpow_mul_sub_two q γ hq
  calc
    1 * (γ * Real.rpow q (γ - 1)) +
        q * (γ * ((γ - 1) * Real.rpow q (γ - 1 - 1))) =
        γ * Real.rpow q (γ - 1) +
          γ * (γ - 1) * (q * Real.rpow q (γ - 2)) := by
            rw [hexp]
            ring
    _ = γ ^ 2 * Real.rpow q (γ - 1) := by rw [hmul]; ring

/-- The second power-weighting expression has the sign required by `(Ls)`.
This calculation also covers `gamma = 1`. -/
theorem powerWeightL₂_formula (γ q : ℝ) (hq : 0 < q) :
    powerWeightL₂ γ q =
      -γ * Real.rpow q (γ - 2) *
        ((1 - γ) * (1 - q) + q) := by
  have hderivFun :
      (fun x : ℝ => deriv (fun y => powerWeight γ y) x) =
        fun x => γ * Real.rpow x (γ - 1) := by
    funext x
    change deriv (fun y : ℝ => y ^ γ) x = γ * x ^ (γ - 1)
    exact Real.deriv_rpow_const x γ
  have hfun :
      (fun x : ℝ => (1 - x) * deriv (fun y => powerWeight γ y) x) =
        fun x => (1 - x) * (γ * Real.rpow x (γ - 1)) := by
    funext x
    exact congrArg (fun t : ℝ => (1 - x) * t) (congrFun hderivFun x)
  have hpow := Real.hasDerivAt_rpow_const
    (x := q) (p := γ - 1) (Or.inl hq.ne')
  have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) q := by
    convert (hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q) using 1
    · ext x
      simp
    · ring
  have hprod := hlin.mul (hpow.const_mul γ)
  have hAt : HasDerivAt
      (fun x : ℝ => (1 - x) * deriv (fun y => powerWeight γ y) x)
      ((-1) * (γ * Real.rpow q (γ - 1)) +
        (1 - q) * (γ * ((γ - 1) * Real.rpow q (γ - 1 - 1)))) q := by
    exact hprod.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => congrFun hfun x)
  rw [powerWeightL₂, hAt.deriv]
  have hexp : γ - 1 - 1 = γ - 2 := by ring
  have hmul := rpow_mul_sub_two q γ hq
  calc
    -1 * (γ * Real.rpow q (γ - 1)) +
        (1 - q) * (γ * ((γ - 1) * Real.rpow q (γ - 1 - 1))) =
        -γ * Real.rpow q (γ - 1) +
          γ * (γ - 1) * ((1 - q) * Real.rpow q (γ - 2)) := by
            rw [hexp]
            ring
    _ = -γ * Real.rpow q (γ - 2) *
        ((1 - γ) * (1 - q) + q) := by
          linear_combination γ * hmul

/-- The second positive curvature quantity in the manuscript's definition
`L(q) = min{(q w')', -((1-q)w')'}`. -/
theorem neg_powerWeightL₂_formula (γ q : ℝ) (hq : 0 < q) :
    -powerWeightL₂ γ q =
      γ * Real.rpow q (γ - 2) * (1 - γ + γ * q) := by
  rw [powerWeightL₂_formula γ q hq]
  ring

/-- The actual lower-curvature quantity `L` for the power weighting
`w(q)=q^γ`. -/
noncomputable def powerWeightL (γ q : ℝ) : ℝ :=
  min (powerWeightL₁ γ q) (-powerWeightL₂ γ q)

theorem powerWeightL_formula (γ q : ℝ) (hq : 0 < q) :
    powerWeightL γ q =
      min (γ ^ 2 * Real.rpow q (γ - 1))
        (γ * Real.rpow q (γ - 2) * (1 - γ + γ * q)) := by
  rw [powerWeightL, powerWeightL₁_formula γ q hq,
    neg_powerWeightL₂_formula γ q hq]

/-- On every interval `(0,q₊]` with `q₊ ≤ 1`, the manuscript's `L(q)` has
the explicit positive lower bound needed in Lemma `lem:quant`. -/
theorem powerWeightL_lower_bound (γ q qPlus : ℝ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hq : 0 < q) (hqPlus : 0 < qPlus)
    (hqqPlus : q ≤ qPlus) (hqPlusOne : qPlus ≤ 1) :
    γ ^ 2 * Real.rpow qPlus (γ - 1) ≤ powerWeightL γ q ∧
      0 < γ ^ 2 * Real.rpow qPlus (γ - 1) := by
  have hexp : γ - 1 ≤ 0 := by linarith
  have hbase := Real.rpow_le_rpow_of_nonpos hq hqqPlus hexp
  have hpowq : 0 < Real.rpow q (γ - 2) :=
    Real.rpow_pos_of_pos hq _
  have hqle1 : q ≤ 1 := hqqPlus.trans hqPlusOne
  have hbracket : γ * q ≤ (1 - γ) * (1 - q) + q := by
    have hprod := mul_nonneg (sub_nonneg.mpr hγ1)
      (sub_nonneg.mpr hqle1)
    nlinarith
  have hfirst :
      γ ^ 2 * Real.rpow qPlus (γ - 1) ≤ powerWeightL₁ γ q := by
    rw [powerWeightL₁_formula γ q hq]
    exact mul_le_mul_of_nonneg_left hbase (sq_nonneg γ)
  have hsecond :
      γ ^ 2 * Real.rpow qPlus (γ - 1) ≤ -powerWeightL₂ γ q := by
    rw [neg_powerWeightL₂_formula γ q hq]
    calc
      γ ^ 2 * Real.rpow qPlus (γ - 1) ≤
          γ ^ 2 * Real.rpow q (γ - 1) :=
        mul_le_mul_of_nonneg_left hbase (sq_nonneg γ)
      _ = γ ^ 2 * (q * Real.rpow q (γ - 2)) := by
        rw [rpow_mul_sub_two q γ hq]
      _ = (γ * Real.rpow q (γ - 2)) * (γ * q) := by ring
      _ ≤ (γ * Real.rpow q (γ - 2)) *
          ((1 - γ) * (1 - q) + q) :=
        mul_le_mul_of_nonneg_left hbracket
          (mul_nonneg hγ.le hpowq.le)
      _ = γ * Real.rpow q (γ - 2) * (1 - γ + γ * q) := by ring
  refine ⟨le_min_iff.mpr ⟨hfirst, hsecond⟩, ?_⟩
  exact mul_pos (sq_pos_of_pos hγ) (Real.rpow_pos_of_pos hqPlus _)

/-- Power weighting satisfies the manuscript's `(Ls)` condition by direct
differentiation; no positivity assumption on `tau` or `eta` is used here. -/
theorem powerWeight_satisfies_Ls (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    LsCondition (powerWeight γ) := by
  constructor
  · intro q hq
    have hqpos : q ≠ 0 := ne_of_gt hq.1
    have hcont : ContDiffAt ℝ 3 (fun x : ℝ => x ^ γ) q :=
      Real.contDiffAt_rpow_const_of_ne hqpos
    exact hcont.contDiffWithinAt
  · intro q hq
    have hqpos : 0 < q := hq.1
    have hq1 : q < 1 := hq.2
    change 0 < powerWeightL₁ γ q ∧ powerWeightL₂ γ q < 0
    rw [powerWeightL₁_formula γ q hqpos,
      powerWeightL₂_formula γ q hqpos]
    constructor
    · exact mul_pos (sq_pos_of_pos hγ) (Real.rpow_pos_of_pos hqpos _)
    · have hfactor : 0 < (1 - γ) * (1 - q) + q := by positivity
      have hpow : 0 < Real.rpow q (γ - 2) :=
        Real.rpow_pos_of_pos hqpos _
      have hpositive : 0 < γ * Real.rpow q (γ - 2) *
          ((1 - γ) * (1 - q) + q) :=
        mul_pos (mul_pos hγ hpow) hfactor
      nlinarith

noncomputable def powerWeightFirstDerivative (γ q : ℝ) : ℝ :=
  γ * Real.rpow q (γ - 1)

noncomputable def powerWeightSecondDerivative (γ q : ℝ) : ℝ :=
  γ * (γ - 1) * Real.rpow q (γ - 2)

theorem powerWeightL₁_eq_derivatives (γ q : ℝ) (hq : 0 < q) :
    powerWeightL₁ γ q =
      powerWeightFirstDerivative γ q +
        q * powerWeightSecondDerivative γ q := by
  rw [powerWeightL₁_formula γ q hq]
  unfold powerWeightFirstDerivative powerWeightSecondDerivative
  calc
    γ ^ 2 * Real.rpow q (γ - 1) =
        γ * Real.rpow q (γ - 1) +
          γ * (γ - 1) * (q * Real.rpow q (γ - 2)) := by
            rw [rpow_mul_sub_two q γ hq]
            ring
    _ = γ * Real.rpow q (γ - 1) +
          q * (γ * (γ - 1) * Real.rpow q (γ - 2)) := by ring

theorem powerWeightL₂_eq_derivatives (γ q : ℝ) (hq : 0 < q) :
    powerWeightL₂ γ q =
      -powerWeightFirstDerivative γ q +
        (1 - q) * powerWeightSecondDerivative γ q := by
  rw [powerWeightL₂_formula γ q hq]
  unfold powerWeightFirstDerivative powerWeightSecondDerivative
  rw [← rpow_mul_sub_two q γ hq]
  ring

/-- Every power-weighting bracket in Appendix `app:compare` is strictly
negative when both the original and shifted probabilities lie in `[0,1]`. -/
theorem powerWeight_comparison_bracket_neg (γ q qSharp : ℝ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hq : 0 < q) (hq1 : q ≤ 1)
    (hqSharp : 0 ≤ qSharp) (hqSharp1 : qSharp ≤ 1) :
    -powerWeightFirstDerivative γ q +
        powerWeightSecondDerivative γ q * (qSharp - q) < 0 := by
  have hfactor : 0 < (1 - γ) * (1 - q) + q := by
    positivity
  have hpow : 0 < Real.rpow q (γ - 2) :=
    Real.rpow_pos_of_pos hq _
  have hL₁ : 0 < powerWeightL₁ γ q := by
    rw [powerWeightL₁_formula γ q hq]
    exact mul_pos (sq_pos_of_pos hγ) (Real.rpow_pos_of_pos hq _)
  have hL₂ : powerWeightL₂ γ q < 0 := by
    rw [powerWeightL₂_formula γ q hq]
    have hpos : 0 < γ * Real.rpow q (γ - 2) *
        ((1 - γ) * (1 - q) + q) :=
      mul_pos (mul_pos hγ hpow) hfactor
    nlinarith
  have hL₁eq := powerWeightL₁_eq_derivatives γ q hq
  have hL₂eq := powerWeightL₂_eq_derivatives γ q hq
  by_cases hw₂ : 0 ≤ powerWeightSecondDerivative γ q
  · have harg : qSharp - q ≤ 1 - q := by linarith
    have hmul := mul_le_mul_of_nonneg_right harg hw₂
    have hle :
        -powerWeightFirstDerivative γ q +
          powerWeightSecondDerivative γ q * (qSharp - q) ≤
        powerWeightL₂ γ q := by
      rw [hL₂eq]
      nlinarith
    exact lt_of_le_of_lt hle hL₂
  · have hw₂neg : powerWeightSecondDerivative γ q < 0 := lt_of_not_ge hw₂
    have harg : -q ≤ qSharp - q := by linarith
    have hmul := mul_le_mul_of_nonpos_left harg hw₂neg.le
    have hle :
        -powerWeightFirstDerivative γ q +
          powerWeightSecondDerivative γ q * (qSharp - q) ≤
        -powerWeightL₁ γ q := by
      rw [hL₁eq]
      nlinarith
    have hneg : -powerWeightL₁ γ q < 0 := by linarith
    exact lt_of_le_of_lt hle hneg

theorem powerWeight_comparison_bracket_le_negL
    (γ q qSharp : ℝ) (hq : 0 < q)
    (hqSharp : 0 ≤ qSharp) (hqSharp1 : qSharp ≤ 1) :
    -powerWeightFirstDerivative γ q +
        powerWeightSecondDerivative γ q * (qSharp - q) ≤
      -powerWeightL γ q := by
  have hL₁eq := powerWeightL₁_eq_derivatives γ q hq
  have hL₂eq := powerWeightL₂_eq_derivatives γ q hq
  by_cases hw₂ : 0 ≤ powerWeightSecondDerivative γ q
  · have harg : qSharp - q ≤ 1 - q := by linarith
    have hmul := mul_le_mul_of_nonneg_right harg hw₂
    have hle :
        -powerWeightFirstDerivative γ q +
          powerWeightSecondDerivative γ q * (qSharp - q) ≤
        powerWeightL₂ γ q := by
      rw [hL₂eq]
      nlinarith
    have hL₂bound : powerWeightL₂ γ q ≤ -powerWeightL γ q := by
      have h := neg_le_neg
        (min_le_right (powerWeightL₁ γ q) (-powerWeightL₂ γ q))
      simpa [powerWeightL] using h
    exact hle.trans hL₂bound
  · have hw₂neg : powerWeightSecondDerivative γ q < 0 := lt_of_not_ge hw₂
    have harg : -q ≤ qSharp - q := by linarith
    have hmul := mul_le_mul_of_nonpos_left harg hw₂neg.le
    have hle :
        -powerWeightFirstDerivative γ q +
          powerWeightSecondDerivative γ q * (qSharp - q) ≤
        -powerWeightL₁ γ q := by
      rw [hL₁eq]
      nlinarith
    have hL₁bound : -powerWeightL₁ γ q ≤ -powerWeightL γ q := by
      have h := neg_le_neg
        (min_le_left (powerWeightL₁ γ q) (-powerWeightL₂ γ q))
      simpa [powerWeightL] using h
    exact hle.trans hL₁bound

#print axioms powerWeight_comparison_bracket_le_negL

#print axioms powerWeight_comparison_bracket_neg

/-- Exponential coordinates on the comparison curve in Appendix `app:compare`. -/
noncomputable def comparisonPathX (z σ : ℝ) : ℝ := z * Real.exp (-σ)
noncomputable def comparisonPathY (z σ : ℝ) : ℝ := z * Real.exp σ

/-- The payoff-block part of `V` in Appendix `app:compare`. -/
noncomputable def comparisonV (τ ρ η γ x y : ℝ) : ℝ :=
  τ * Real.rpow (Q1 ρ η x y) γ +
    (1 - 2 * τ) * Real.rpow (Q2 ρ η x y) γ +
    τ * Real.rpow (Q3 ρ η x y) γ

/-- `F = -x V_x` on the manuscript's exponential comparison path. -/
noncomputable def comparisonF (τ ρ η γ z σ : ℝ) : ℝ :=
  -comparisonPathX z σ * γ *
    modelPayoffSlope τ ρ η γ (comparisonPathX z σ) (comparisonPathY z σ)

noncomputable def comparisonFAt (τ ρ η γ x y : ℝ) : ℝ :=
  -x * γ * modelPayoffSlope τ ρ η γ x y

theorem comparisonV_first_partial
    (τ ρ η γ x y : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    deriv (fun u : ℝ => comparisonV τ ρ η γ u y) x =
      γ * modelPayoffSlope τ ρ η γ x y := by
  have h := modelIncentive_eq_normalized_value_deriv
    τ ρ η γ 0 x y hρ hη hx hx1 hy hy1
  simpa [modelIncentive, modelValueNormalized, comparisonV] using h.symm

theorem comparisonFAt_eq_negative_partial
    (τ ρ η γ x y : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    comparisonFAt τ ρ η γ x y =
      -x * deriv (fun u : ℝ => comparisonV τ ρ η γ u y) x := by
  rw [comparisonFAt, comparisonV_first_partial τ ρ η γ x y
    hρ hη hx hx1 hy hy1]
  ring

 #print axioms comparisonV_first_partial

noncomputable def comparisonPathLIntegrand
    (τ η γ ρ z σ : ℝ) : ℝ :=
  comparisonPathX z σ * (1 - τ * η) *
    min (powerWeightL γ
          (Q1 ρ η (comparisonPathX z σ) (comparisonPathY z σ)))
      (min (powerWeightL γ
            (Q2 ρ η (comparisonPathX z σ) (comparisonPathY z σ)))
          (powerWeightL γ
            (Q3 ρ η (comparisonPathX z σ) (comparisonPathY z σ))))

noncomputable def modelComparisonDeltaOnPath
    (τ ρ η γ C z σ : ℝ) : ℝ :=
  comparisonPathX z σ *
      modelIncentive τ ρ η γ C
        (comparisonPathX z σ) (comparisonPathY z σ) -
    diagonalDirection τ ρ η γ C z

theorem weighted_model_incentive_decomposition
    (τ ρ η γ C x y : ℝ) (hxy : 0 < x * y) :
    x * modelIncentive τ ρ η γ C x y =
      -comparisonFAt τ ρ η γ x y +
        C * γ * Real.rpow ρ γ * Real.rpow (x * y) γ := by
  have hpow := rpow_mul_sub_one (x * y) γ hxy
  unfold modelIncentive comparisonFAt
  rw [← hpow]
  ring

theorem modelComparisonDeltaOnPath_eq_F_difference
    (τ ρ η γ C z σ : ℝ) (hρ : 0 < ρ) (hz : 0 < z)
    (hx : 0 < comparisonPathX z σ)
    (hy : 0 < comparisonPathY z σ) :
    modelComparisonDeltaOnPath τ ρ η γ C z σ =
      comparisonF τ ρ η γ z 0 - comparisonF τ ρ η γ z σ := by
  have hprod :
      comparisonPathX z σ * comparisonPathY z σ = z * z := by
    calc
      comparisonPathX z σ * comparisonPathY z σ =
          z * z * (Real.exp (-σ) * Real.exp σ) := by
            simp [comparisonPathX, comparisonPathY]
            ring
      _ = z * z * Real.exp (-σ + σ) := by rw [← Real.exp_add]
      _ = z * z := by simp
  have hpath := weighted_model_incentive_decomposition τ ρ η γ C
    (comparisonPathX z σ) (comparisonPathY z σ) (mul_pos hx hy)
  have hdiag := weighted_model_incentive_decomposition τ ρ η γ C z z
    (mul_pos hz hz)
  calc
    modelComparisonDeltaOnPath τ ρ η γ C z σ =
        comparisonPathX z σ *
            modelIncentive τ ρ η γ C
              (comparisonPathX z σ) (comparisonPathY z σ) -
          z * modelIncentive τ ρ η γ C z z := by
            unfold modelComparisonDeltaOnPath
            rw [← modelIncentive_diagonal_direction τ ρ η γ C z hρ hz]
    _ = comparisonF τ ρ η γ z 0 - comparisonF τ ρ η γ z σ := by
          rw [hpath, hdiag, hprod]
          simp [comparisonF, comparisonFAt, comparisonPathX,
            comparisonPathY]
          ring

#print axioms modelComparisonDeltaOnPath_eq_F_difference

private theorem comparisonPathX_hasDerivAt (z σ : ℝ) :
    HasDerivAt (fun u : ℝ => comparisonPathX z u)
      (-comparisonPathX z σ) σ := by
  have hneg : HasDerivAt (fun u : ℝ => -u) (-1) σ := by
    convert (hasDerivAt_const σ (0 : ℝ)).sub (hasDerivAt_id σ) using 1
    · ext u
      simp
    · ring
  have hexp := (Real.hasDerivAt_exp (-σ)).comp σ hneg
  have hmul := hexp.const_mul z
  convert hmul using 1 <;> simp [comparisonPathX] <;> ring

private theorem comparisonPathY_hasDerivAt (z σ : ℝ) :
    HasDerivAt (fun u : ℝ => comparisonPathY z u)
      (comparisonPathY z σ) σ := by
  have hexp := (Real.hasDerivAt_exp σ).comp σ (hasDerivAt_id σ)
  have hmul := hexp.const_mul z
  convert hmul using 1 <;> simp [comparisonPathY]

private theorem hasDerivAt_bilinearPath
    (a b c d : ℝ) (X Y : ℝ → ℝ) (x' y' σ : ℝ)
    (hX : HasDerivAt X x' σ) (hY : HasDerivAt Y y' σ) :
    HasDerivAt (fun u : ℝ => a + b * X u + c * Y u + d * X u * Y u)
      (b * x' + c * y' + d * (x' * Y σ + X σ * y')) σ := by
  have hB := hX.const_mul b
  have hC := hY.const_mul c
  have hXY := (hX.mul hY).const_mul d
  have hsum := (((hasDerivAt_const σ a).add hB).add hC).add hXY
  convert hsum using 1
  · ext u
    change a + b * X u + c * Y u + d * X u * Y u =
      a + b * X u + c * Y u + d * (X u * Y u)
    ring
  · ring

private theorem hasDerivAt_affinePath
    (a b : ℝ) (Y : ℝ → ℝ) (y' σ : ℝ)
    (hY : HasDerivAt Y y' σ) :
    HasDerivAt (fun u : ℝ => a + b * Y u) (b * y') σ := by
  have hB := hY.const_mul b
  convert (hasDerivAt_const σ a).add hB using 1
  all_goals
    first
    | (ext u; ring)
    | ring

private theorem comparisonQ1Path_hasDerivAt
    (ρ η z σ : ℝ) :
    HasDerivAt
      (fun u : ℝ => Q1 ρ η (comparisonPathX z u) (comparisonPathY z u))
      (-comparisonTheta1 η * comparisonShift1
        (comparisonPathX z σ) (comparisonPathY z σ)) σ := by
  have hx := comparisonPathX_hasDerivAt z σ
  have hy := comparisonPathY_hasDerivAt z σ
  have h := hasDerivAt_bilinearPath 1 (η - 1) (η - 1)
    (ρ + 1 - 2 * η) (comparisonPathX z) (comparisonPathY z)
    (-comparisonPathX z σ) (comparisonPathY z σ) σ hx hy
  convert h using 1
  · ext u
    simp [Q1, comparisonPathX, comparisonPathY]
    ring
  · simp [comparisonTheta1, comparisonShift1]
    ring

private theorem comparisonQ2Path_hasDerivAt
    (ρ η z σ : ℝ) :
    HasDerivAt
      (fun u : ℝ => Q2 ρ η (comparisonPathX z u) (comparisonPathY z u))
      (-comparisonTheta2 η * comparisonShift2 η
        (comparisonPathX z σ) (comparisonPathY z σ)) σ := by
  have hx := comparisonPathX_hasDerivAt z σ
  have hy := comparisonPathY_hasDerivAt z σ
  have h := hasDerivAt_bilinearPath 1 (-1) (η - 1)
    (ρ + 1 - η) (comparisonPathX z) (comparisonPathY z)
    (-comparisonPathX z σ) (comparisonPathY z σ) σ hx hy
  convert h using 1
  · ext u
    simp [Q2, comparisonPathX, comparisonPathY]
    ring
  · simp [comparisonTheta2, comparisonShift2]
    ring

private theorem comparisonQ3Path_hasDerivAt
    (ρ η z σ : ℝ) :
    HasDerivAt
      (fun u : ℝ => Q3 ρ η (comparisonPathX z u) (comparisonPathY z u))
      (-comparisonTheta3 η * comparisonShift3
        (comparisonPathX z σ) (comparisonPathY z σ)) σ := by
  have hx := comparisonPathX_hasDerivAt z σ
  have hy := comparisonPathY_hasDerivAt z σ
  have h := hasDerivAt_bilinearPath 1 (-1) (-1)
    (ρ + 1) (comparisonPathX z) (comparisonPathY z)
    (-comparisonPathX z σ) (comparisonPathY z σ) σ hx hy
  convert h using 1
  · ext u
    simp [Q3, comparisonPathX, comparisonPathY]
    ring
  · simp [comparisonTheta3, comparisonShift3]
    ring

private theorem comparisonD1Path_hasDerivAt
    (ρ η z σ : ℝ) :
    HasDerivAt (fun u : ℝ => dQ1Own ρ η (comparisonPathY z u))
      ((ρ + 1 - 2 * η) * comparisonPathY z σ) σ := by
  have hy := comparisonPathY_hasDerivAt z σ
  have h := hasDerivAt_affinePath (η - 1) (ρ + 1 - 2 * η)
    (comparisonPathY z) (comparisonPathY z σ) σ hy
  convert h using 1
  all_goals
    first
    | (ext u; simp [dQ1Own]; ring)
    | ring

private theorem comparisonD2Path_hasDerivAt
    (ρ η z σ : ℝ) :
    HasDerivAt (fun u : ℝ => dQ2Own ρ η (comparisonPathY z u))
      ((ρ + 1 - η) * comparisonPathY z σ) σ := by
  have hy := comparisonPathY_hasDerivAt z σ
  have h := hasDerivAt_affinePath (-1) (ρ + 1 - η)
    (comparisonPathY z) (comparisonPathY z σ) σ hy
  convert h using 1
  all_goals
    first
    | (ext u; simp [dQ2Own]; ring)
    | ring

private theorem comparisonD3Path_hasDerivAt
    (ρ z σ : ℝ) :
    HasDerivAt (fun u : ℝ => dQ3Own ρ (comparisonPathY z u))
      ((ρ + 1) * comparisonPathY z σ) σ := by
  have hy := comparisonPathY_hasDerivAt z σ
  have h := hasDerivAt_affinePath (-1) (ρ + 1)
    (comparisonPathY z) (comparisonPathY z σ) σ hy
  convert h using 1
  all_goals
    first
    | (ext u; simp [dQ3Own]; ring)
    | ring

set_option maxHeartbeats 1000000 in
private theorem hasDerivAt_powerWeightedTerm
    (a γ : ℝ) (X Q D : ℝ → ℝ) (q' d' σ : ℝ)
    (hX : HasDerivAt X (-X σ) σ) (hQ : HasDerivAt Q q' σ)
    (hD : HasDerivAt D d' σ) (hq : Q σ ≠ 0) :
    HasDerivAt
      (fun u : ℝ => -X u *
        (a * γ * Real.rpow (Q u) (γ - 1) * D u))
      (X σ * (a * γ * Real.rpow (Q σ) (γ - 1) * D σ) -
        X σ * (a * γ *
          ((γ - 1) * Real.rpow (Q σ) (γ - 2) * q' * D σ +
            Real.rpow (Q σ) (γ - 1) * d'))) σ := by
  have hpow := (Real.hasDerivAt_rpow_const
    (x := Q σ) (p := γ - 1) (Or.inl hq)).comp σ hQ
  have hweighted := (hpow.const_mul γ).mul hD
  have hscaled := hweighted.const_mul a
  have hterm := hX.neg.mul hscaled
  have hexp₁ : γ - 1 = -1 + γ := by ring
  have hexp₂ : γ - 1 - 1 = γ - 2 := by ring
  convert hterm using 1
  · ext u
    simp only [Pi.mul_apply, Pi.neg_apply, Function.comp_apply]
    rw [hexp₁]
    congr 1
    ac_rfl
  · simp only [Pi.mul_apply, Pi.neg_apply, Function.comp_apply]
    rw [hexp₂, hexp₁]
    let r₁ : ℝ := Real.rpow (Q σ) (-1 + γ)
    let r₂ : ℝ := Real.rpow (Q σ) (γ - 2)
    change
      X σ * (a * γ * r₁ * D σ) -
          X σ * (a * γ *
            ((-1 + γ) * r₂ * q' * D σ + r₁ * d')) =
        -(-X σ) * (a * (γ * r₁ * D σ)) +
          (-X σ) * (a *
            (γ * ((-1 + γ) * r₂ * q') * D σ +
              γ * r₁ * d'))
    ring

noncomputable def comparisonFDerivativeRaw
    (τ ρ η γ x y : ℝ) : ℝ :=
  x * (τ * γ * Real.rpow (Q1 ρ η x y) (γ - 1) * dQ1Own ρ η y -
      τ * γ *
        ((γ - 1) * Real.rpow (Q1 ρ η x y) (γ - 2) *
            (-comparisonTheta1 η * comparisonShift1 x y) * dQ1Own ρ η y +
          Real.rpow (Q1 ρ η x y) (γ - 1) *
            ((ρ + 1 - 2 * η) * y))) +
    x * ((1 - 2 * τ) * γ * Real.rpow (Q2 ρ η x y) (γ - 1) *
        dQ2Own ρ η y -
      (1 - 2 * τ) * γ *
        ((γ - 1) * Real.rpow (Q2 ρ η x y) (γ - 2) *
            (-comparisonTheta2 η * comparisonShift2 η x y) *
            dQ2Own ρ η y +
          Real.rpow (Q2 ρ η x y) (γ - 1) * ((ρ + 1 - η) * y))) +
    x * (τ * γ * Real.rpow (Q3 ρ η x y) (γ - 1) * dQ3Own ρ y -
      τ * γ *
        ((γ - 1) * Real.rpow (Q3 ρ η x y) (γ - 2) *
            (-comparisonTheta3 η * comparisonShift3 x y) * dQ3Own ρ y +
          Real.rpow (Q3 ρ η x y) (γ - 1) * ((ρ + 1) * y)))

set_option maxHeartbeats 1000000 in
theorem comparisonF_hasDerivAt_actual_path
    (τ ρ η γ z σ : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hx : 0 < comparisonPathX z σ) (hx1 : comparisonPathX z σ < 1)
    (hy : 0 < comparisonPathY z σ)
    (hyBound : comparisonPathY z σ ≤ 1) :
    HasDerivAt (fun u : ℝ => comparisonF τ ρ η γ z u)
      (comparisonFDerivativeRaw τ ρ η γ
        (comparisonPathX z σ) (comparisonPathY z σ)) σ := by
  let X := comparisonPathX z
  let Y := comparisonPathY z
  let q1Path := fun u : ℝ => Q1 ρ η (X u) (Y u)
  let q2Path := fun u : ℝ => Q2 ρ η (X u) (Y u)
  let q3Path := fun u : ℝ => Q3 ρ η (X u) (Y u)
  let d1Path := fun u : ℝ => dQ1Own ρ η (Y u)
  let d2Path := fun u : ℝ => dQ2Own ρ η (Y u)
  let d3Path := fun u : ℝ => dQ3Own ρ (Y u)
  have hX : HasDerivAt X (-X σ) σ := by
    simpa [X] using comparisonPathX_hasDerivAt z σ
  have hY : HasDerivAt Y (Y σ) σ := by
    simpa [Y] using comparisonPathY_hasDerivAt z σ
  have hq1pos : 0 < q1Path σ := by
    exact Q1_pos_y_le_one ρ η (X σ) (Y σ) hρ hη hx hx1 hy hyBound
  have hq2pos : 0 < q2Path σ := by
    exact Q2_pos_y_le_one ρ η (X σ) (Y σ) hρ hη hx hx1 hy hyBound
  have hq3pos : 0 < q3Path σ := by
    exact Q3_pos_y_le_one ρ η (X σ) (Y σ) hρ hx hx1 hy hyBound
  have hq₁ := comparisonQ1Path_hasDerivAt ρ η z σ
  have hq₂ := comparisonQ2Path_hasDerivAt ρ η z σ
  have hq₃ := comparisonQ3Path_hasDerivAt ρ η z σ
  have hd₁ := comparisonD1Path_hasDerivAt ρ η z σ
  have hd₂ := comparisonD2Path_hasDerivAt ρ η z σ
  have hd₃ := comparisonD3Path_hasDerivAt ρ z σ
  have hterm1 := hasDerivAt_powerWeightedTerm τ γ X q1Path d1Path
    (-comparisonTheta1 η * comparisonShift1 (X σ) (Y σ))
    ((ρ + 1 - 2 * η) * Y σ) σ hX hq₁ hd₁ hq1pos.ne'
  have hterm2 := hasDerivAt_powerWeightedTerm (1 - 2 * τ) γ X q2Path d2Path
    (-comparisonTheta2 η * comparisonShift2 η (X σ) (Y σ))
    ((ρ + 1 - η) * Y σ) σ hX hq₂ hd₂ hq2pos.ne'
  have hterm3 := hasDerivAt_powerWeightedTerm τ γ X q3Path d3Path
    (-comparisonTheta3 η * comparisonShift3 (X σ) (Y σ))
    ((ρ + 1) * Y σ) σ hX hq₃ hd₃ hq3pos.ne'
  have hsum := (hterm1.add hterm2).add hterm3
  have hfun :
      (fun u : ℝ => comparisonF τ ρ η γ z u) =
        (fun u => (-X u * (τ * γ * Real.rpow (q1Path u) (γ - 1) * d1Path u) +
          -X u * ((1 - 2 * τ) * γ *
            Real.rpow (q2Path u) (γ - 1) * d2Path u)) +
          -X u * (τ * γ * Real.rpow (q3Path u) (γ - 1) * d3Path u)) := by
    funext u
    simp [comparisonF, modelPayoffSlope, X, Y, q1Path, q2Path, q3Path,
      d1Path, d2Path, d3Path]
    ring
  rw [hfun]
  convert hsum using 1
  simp [comparisonFDerivativeRaw, X, Y, q1Path, q2Path, q3Path,
    d1Path, d2Path, d3Path]
  ring

noncomputable def comparisonFDerivativeA1
    (τ ρ η γ x y : ℝ) : ℝ :=
  x * (comparisonA1 τ * comparisonTheta1 η *
        (-powerWeightFirstDerivative γ (Q1 ρ η x y) +
          powerWeightSecondDerivative γ (Q1 ρ η x y) *
            (Q1Sharp ρ η x y - Q1 ρ η x y)) +
      comparisonA2 τ * comparisonTheta2 η *
        (-powerWeightFirstDerivative γ (Q2 ρ η x y) +
          powerWeightSecondDerivative γ (Q2 ρ η x y) *
            (Q2Sharp ρ η x y - Q2 ρ η x y)) +
      comparisonA3 τ * comparisonTheta3 η *
        (-powerWeightFirstDerivative γ (Q3 ρ η x y) +
          powerWeightSecondDerivative γ (Q3 ρ η x y) *
            (Q3Sharp ρ η x y - Q3 ρ η x y)))

theorem comparisonFDerivativeRaw_eq_A1
    (τ ρ η γ x y : ℝ) :
    comparisonFDerivativeRaw τ ρ η γ x y =
      comparisonFDerivativeA1 τ ρ η γ x y := by
  simp [comparisonFDerivativeRaw, comparisonFDerivativeA1,
    comparisonA1, comparisonA2, comparisonA3,
    comparisonTheta1, comparisonTheta2, comparisonTheta3,
    comparisonShift1, comparisonShift2, comparisonShift3,
    powerWeightFirstDerivative, powerWeightSecondDerivative,
    Q1Sharp, Q2Sharp, Q3Sharp, dQ1Own, dQ2Own, dQ3Own]
  ring

theorem comparisonF_deriv_identity
    (τ ρ η γ z σ : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hx : 0 < comparisonPathX z σ) (hx1 : comparisonPathX z σ < 1)
    (hy : 0 < comparisonPathY z σ)
    (hyBound : comparisonPathY z σ ≤ 1) :
    deriv (fun u : ℝ => comparisonF τ ρ η γ z u) σ =
      comparisonFDerivativeA1 τ ρ η γ
        (comparisonPathX z σ) (comparisonPathY z σ) := by
  calc
    deriv (fun u : ℝ => comparisonF τ ρ η γ z u) σ =
        comparisonFDerivativeRaw τ ρ η γ
          (comparisonPathX z σ) (comparisonPathY z σ) :=
      (comparisonF_hasDerivAt_actual_path τ ρ η γ z σ hρ hη
        hx hx1 hy hyBound).deriv
    _ = comparisonFDerivativeA1 τ ρ η γ
          (comparisonPathX z σ) (comparisonPathY z σ) :=
      comparisonFDerivativeRaw_eq_A1 τ ρ η γ _ _

#print axioms comparisonF_deriv_identity

theorem comparisonF_deriv_neg
    (τ ρ η γ z σ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hx : 0 < comparisonPathX z σ) (hx1 : comparisonPathX z σ < 1)
    (hy : 0 < comparisonPathY z σ)
    (hyBound : comparisonPathY z σ ≤ 1) :
    deriv (fun u : ℝ => comparisonF τ ρ η γ z u) σ < 0 := by
  let x := comparisonPathX z σ
  let y := comparisonPathY z σ
  let q1 := Q1 ρ η x y
  let q2 := Q2 ρ η x y
  let q3 := Q3 ρ η x y
  let q1s := Q1Sharp ρ η x y
  let q2s := Q2Sharp ρ η x y
  let q3s := Q3Sharp ρ η x y
  let c1 := comparisonA1 τ * comparisonTheta1 η
  let c2 := comparisonA2 τ * comparisonTheta2 η
  let c3 := comparisonA3 τ * comparisonTheta3 η
  let b1 := -powerWeightFirstDerivative γ q1 +
    powerWeightSecondDerivative γ q1 * (q1s - q1)
  let b2 := -powerWeightFirstDerivative γ q2 +
    powerWeightSecondDerivative γ q2 * (q2s - q2)
  let b3 := -powerWeightFirstDerivative γ q3 +
    powerWeightSecondDerivative γ q3 * (q3s - q3)
  have hq1pos : 0 < q1 := by
    exact Q1_pos_y_le_one ρ η x y hρ hη hx hx1 hy hyBound
  have hq2pos : 0 < q2 := by
    exact Q2_pos_y_le_one ρ η x y hρ hη hx hx1 hy hyBound
  have hq3pos : 0 < q3 := by
    exact Q3_pos_y_le_one ρ η x y hρ hx hx1 hy hyBound
  have hq1bounds := Q1_unit_interval ρ η x y hρ.le hρ1 hη hη1
    hx.le hx1.le hy.le hyBound
  have hq2bounds := Q2_unit_interval ρ η x y hρ.le hρ1 hη hη1
    hx.le hx1.le hy.le hyBound
  have hq3bounds := Q3_unit_interval ρ η x y hρ.le hρ1
    hx.le hx1.le hy.le hyBound
  have hq1sbounds := Q1Sharp_unit_interval ρ η x y hρ.le hρ1 hη hη1
    hx.le hx1.le hy.le hyBound
  have hq2sbounds := Q2Sharp_unit_interval ρ η x y hρ.le hρ1 hη hη1
    hx.le hx1.le hy.le hyBound
  have hq3sbounds := Q3Sharp_unit_interval ρ η x y hρ.le hρ1
    hx.le hx1.le hy.le hyBound
  have hb1 := powerWeight_comparison_bracket_neg γ q1 q1s
    hγ hγ1 hq1pos hq1bounds.2 hq1sbounds.1 hq1sbounds.2
  have hb2 := powerWeight_comparison_bracket_neg γ q2 q2s
    hγ hγ1 hq2pos hq2bounds.2 hq2sbounds.1 hq2sbounds.2
  have hb3 := powerWeight_comparison_bracket_neg γ q3 q3s
    hγ hγ1 hq3pos hq3bounds.2 hq3sbounds.1 hq3sbounds.2
  have hcoeff := comparison_coefficients_nonneg τ η hτ hτ1 hη hη1
  have hcoeffSum := comparison_coefficients_sum τ η hτ hτ1 hη hη1
  have hsome : 0 < c1 ∨ 0 < c2 ∨ 0 < c3 := by
    by_contra h
    push_neg at h
    dsimp [c1, c2, c3] at h
    have hsum := hcoeffSum.1
    simp [comparisonA1, comparisonA2, comparisonA3,
      comparisonTheta1, comparisonTheta2, comparisonTheta3] at hsum
    linarith
  have hweighted : c1 * b1 + c2 * b2 + c3 * b3 < 0 := by
    have hnonpos1 : c1 * b1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff.1 hb1.le
    have hnonpos2 : c2 * b2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff.2.1 hb2.le
    have hnonpos3 : c3 * b3 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff.2.2 hb3.le
    rcases hsome with hc1 | hc2 | hc3
    · have hstrict : c1 * b1 < 0 := mul_neg_of_pos_of_neg hc1 hb1
      linarith
    · have hstrict : c2 * b2 < 0 := mul_neg_of_pos_of_neg hc2 hb2
      linarith
    · have hstrict : c3 * b3 < 0 := mul_neg_of_pos_of_neg hc3 hb3
      linarith
  have hderiv := comparisonF_deriv_identity τ ρ η γ z σ hρ hη
    hx hx1 hy hyBound
  rw [hderiv]
  change x * (c1 * b1 + c2 * b2 + c3 * b3) < 0
  exact mul_neg_of_pos_of_neg hx hweighted

#print axioms comparisonF_deriv_neg

theorem comparisonF_deriv_le_quantitative
    (τ ρ η γ z σ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hx : 0 < comparisonPathX z σ) (hx1 : comparisonPathX z σ < 1)
    (hy : 0 < comparisonPathY z σ)
    (hyBound : comparisonPathY z σ ≤ 1) :
    deriv (fun u : ℝ => comparisonF τ ρ η γ z u) σ ≤
      -comparisonPathX z σ * (1 - τ * η) *
        min (powerWeightL γ
              (Q1 ρ η (comparisonPathX z σ) (comparisonPathY z σ)))
          (min (powerWeightL γ
                (Q2 ρ η (comparisonPathX z σ) (comparisonPathY z σ)))
              (powerWeightL γ
                (Q3 ρ η (comparisonPathX z σ) (comparisonPathY z σ)))) := by
  let x := comparisonPathX z σ
  let y := comparisonPathY z σ
  let q1 := Q1 ρ η x y
  let q2 := Q2 ρ η x y
  let q3 := Q3 ρ η x y
  let q1s := Q1Sharp ρ η x y
  let q2s := Q2Sharp ρ η x y
  let q3s := Q3Sharp ρ η x y
  let c1 := comparisonA1 τ * comparisonTheta1 η
  let c2 := comparisonA2 τ * comparisonTheta2 η
  let c3 := comparisonA3 τ * comparisonTheta3 η
  let l1 := powerWeightL γ q1
  let l2 := powerWeightL γ q2
  let l3 := powerWeightL γ q3
  let lmin := min l1 (min l2 l3)
  let b1 := -powerWeightFirstDerivative γ q1 +
    powerWeightSecondDerivative γ q1 * (q1s - q1)
  let b2 := -powerWeightFirstDerivative γ q2 +
    powerWeightSecondDerivative γ q2 * (q2s - q2)
  let b3 := -powerWeightFirstDerivative γ q3 +
    powerWeightSecondDerivative γ q3 * (q3s - q3)
  have hq1pos : 0 < q1 := by
    exact Q1_pos_y_le_one ρ η x y hρ hη hx hx1 hy hyBound
  have hq2pos : 0 < q2 := by
    exact Q2_pos_y_le_one ρ η x y hρ hη hx hx1 hy hyBound
  have hq3pos : 0 < q3 := by
    exact Q3_pos_y_le_one ρ η x y hρ hx hx1 hy hyBound
  have hq1bounds := Q1_unit_interval ρ η x y hρ.le hρ1 hη hη1
    hx.le hx1.le hy.le hyBound
  have hq2bounds := Q2_unit_interval ρ η x y hρ.le hρ1 hη hη1
    hx.le hx1.le hy.le hyBound
  have hq3bounds := Q3_unit_interval ρ η x y hρ.le hρ1
    hx.le hx1.le hy.le hyBound
  have hq1sbounds := Q1Sharp_unit_interval ρ η x y hρ.le hρ1 hη hη1
    hx.le hx1.le hy.le hyBound
  have hq2sbounds := Q2Sharp_unit_interval ρ η x y hρ.le hρ1 hη hη1
    hx.le hx1.le hy.le hyBound
  have hq3sbounds := Q3Sharp_unit_interval ρ η x y hρ.le hρ1
    hx.le hx1.le hy.le hyBound
  have hb1 := powerWeight_comparison_bracket_le_negL γ q1 q1s
    hq1pos hq1sbounds.1 hq1sbounds.2
  have hb2 := powerWeight_comparison_bracket_le_negL γ q2 q2s
    hq2pos hq2sbounds.1 hq2sbounds.2
  have hb3 := powerWeight_comparison_bracket_le_negL γ q3 q3s
    hq3pos hq3sbounds.1 hq3sbounds.2
  have hcoeff := comparison_coefficients_nonneg τ η hτ hτ1 hη hη1
  have hcoeffSum := comparison_coefficients_sum τ η hτ hτ1 hη hη1
  have hmin1 : lmin ≤ l1 := min_le_left _ _
  have hmin2 : lmin ≤ l2 := (min_le_right _ _).trans (min_le_left _ _)
  have hmin3 : lmin ≤ l3 := (min_le_right _ _).trans (min_le_right _ _)
  have hb1' : b1 ≤ -lmin := hb1.trans (neg_le_neg hmin1)
  have hb2' : b2 ≤ -lmin := hb2.trans (neg_le_neg hmin2)
  have hb3' : b3 ≤ -lmin := hb3.trans (neg_le_neg hmin3)
  have hsumcoeff : c1 + c2 + c3 = 1 - τ * η := by
    simpa [c1, c2, c3, comparisonA1, comparisonA2, comparisonA3,
      comparisonTheta1, comparisonTheta2, comparisonTheta3] using hcoeffSum.1
  have hweighted :
      c1 * b1 + c2 * b2 + c3 * b3 ≤ -(1 - τ * η) * lmin := by
    have ht1 := mul_le_mul_of_nonneg_left hb1' hcoeff.1
    have ht2 := mul_le_mul_of_nonneg_left hb2' hcoeff.2.1
    have ht3 := mul_le_mul_of_nonneg_left hb3' hcoeff.2.2
    calc
      c1 * b1 + c2 * b2 + c3 * b3 ≤
          c1 * (-lmin) + c2 * (-lmin) + c3 * (-lmin) := by
            linarith
      _ = -(1 - τ * η) * lmin := by rw [← hsumcoeff]; ring
  have hderiv := comparisonF_deriv_identity τ ρ η γ z σ hρ hη
    hx hx1 hy hyBound
  rw [hderiv]
  change x * (c1 * b1 + c2 * b2 + c3 * b3) ≤
    -x * (1 - τ * η) * lmin
  calc
    x * (c1 * b1 + c2 * b2 + c3 * b3) ≤
        x * (-(1 - τ * η) * lmin) :=
      mul_le_mul_of_nonneg_left hweighted hx.le
    _ = -x * (1 - τ * η) * lmin := by ring

#print axioms comparisonF_deriv_le_quantitative

private theorem continuousOn_rpow_comp_of_pos
    {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (hpos : ∀ x ∈ s, 0 < f x) (p : ℝ) :
    ContinuousOn (fun x => Real.rpow (f x) p) s := by
  intro x hx
  exact (Real.continuousAt_rpow_const (f x) p
    (Or.inl (hpos x hx).ne')).comp_continuousWithinAt (hf x hx)

private theorem ContinuousOn.min_comp {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => min (f x) (g x)) s := by
  intro x hx
  exact (hf x hx).min (hg x hx)

set_option maxHeartbeats 4000000 in
theorem modelComparisonDeltaOnPath_ge_integral
    (τ ρ η γ C z s : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hs : 0 ≤ s)
    (hpath : ∀ u ∈ Icc (0 : ℝ) s,
      0 < comparisonPathX z u ∧
        comparisonPathX z u < 1 ∧
          0 < comparisonPathY z u ∧ comparisonPathY z u ≤ 1) :
    modelComparisonDeltaOnPath τ ρ η γ C z s ≥
        ∫ u in (0 : ℝ)..s, comparisonPathLIntegrand τ η γ ρ z u ∧
      IntervalIntegrable (fun u => comparisonPathLIntegrand τ η γ ρ z u)
        MeasureTheory.volume 0 s := by
  let interval := Icc (0 : ℝ) s
  let X := fun u : ℝ => comparisonPathX z u
  let Y := fun u : ℝ => comparisonPathY z u
  let q1 := fun u : ℝ => Q1 ρ η (X u) (Y u)
  let q2 := fun u : ℝ => Q2 ρ η (X u) (Y u)
  let q3 := fun u : ℝ => Q3 ρ η (X u) (Y u)
  have hXcont : ContinuousOn X interval := by
    dsimp [X, interval]
    fun_prop [comparisonPathX]
  have hYcont : ContinuousOn Y interval := by
    dsimp [Y, interval]
    fun_prop [comparisonPathY]
  have hq1cont : ContinuousOn q1 interval := by
    dsimp [q1, X, Y, interval]
    fun_prop [Q1, comparisonPathX, comparisonPathY]
  have hq2cont : ContinuousOn q2 interval := by
    dsimp [q2, X, Y, interval]
    fun_prop [Q2, comparisonPathX, comparisonPathY]
  have hq3cont : ContinuousOn q3 interval := by
    dsimp [q3, X, Y, interval]
    fun_prop [Q3, comparisonPathX, comparisonPathY]
  have hq1pos : ∀ u ∈ interval, 0 < q1 u := by
    intro u hu
    have hp := hpath u hu
    exact Q1_pos_y_le_one ρ η (X u) (Y u) hρ hη hp.1 hp.2.1
      hp.2.2.1 hp.2.2.2
  have hq2pos : ∀ u ∈ interval, 0 < q2 u := by
    intro u hu
    have hp := hpath u hu
    exact Q2_pos_y_le_one ρ η (X u) (Y u) hρ hη hp.1 hp.2.1
      hp.2.2.1 hp.2.2.2
  have hq3pos : ∀ u ∈ interval, 0 < q3 u := by
    intro u hu
    have hp := hpath u hu
    exact Q3_pos_y_le_one ρ η (X u) (Y u) hρ hp.1 hp.2.1
      hp.2.2.1 hp.2.2.2
  have hq1m1 : ContinuousOn (fun u => Real.rpow (q1 u) (γ - 1)) interval :=
    continuousOn_rpow_comp_of_pos hq1cont hq1pos _
  have hq1m2 : ContinuousOn (fun u => Real.rpow (q1 u) (γ - 2)) interval :=
    continuousOn_rpow_comp_of_pos hq1cont hq1pos _
  have hq2m1 : ContinuousOn (fun u => Real.rpow (q2 u) (γ - 1)) interval :=
    continuousOn_rpow_comp_of_pos hq2cont hq2pos _
  have hq2m2 : ContinuousOn (fun u => Real.rpow (q2 u) (γ - 2)) interval :=
    continuousOn_rpow_comp_of_pos hq2cont hq2pos _
  have hq3m1 : ContinuousOn (fun u => Real.rpow (q3 u) (γ - 1)) interval :=
    continuousOn_rpow_comp_of_pos hq3cont hq3pos _
  have hq3m2 : ContinuousOn (fun u => Real.rpow (q3 u) (γ - 2)) interval :=
    continuousOn_rpow_comp_of_pos hq3cont hq3pos _
  have hconstγ : ContinuousOn (fun _ : ℝ => γ) interval := continuousOn_const
  have hconstγ2 : ContinuousOn (fun _ : ℝ => γ ^ 2) interval := continuousOn_const
  have hlinear1 : ContinuousOn (fun u => 1 - γ + γ * q1 u) interval := by
    change ContinuousOn ((fun _ : ℝ => 1 - γ) + (fun u => γ * q1 u)) interval
    exact continuousOn_const.add (hconstγ.mul hq1cont)
  have hlinear2 : ContinuousOn (fun u => 1 - γ + γ * q2 u) interval := by
    change ContinuousOn ((fun _ : ℝ => 1 - γ) + (fun u => γ * q2 u)) interval
    exact continuousOn_const.add (hconstγ.mul hq2cont)
  have hlinear3 : ContinuousOn (fun u => 1 - γ + γ * q3 u) interval := by
    change ContinuousOn ((fun _ : ℝ => 1 - γ) + (fun u => γ * q3 u)) interval
    exact continuousOn_const.add (hconstγ.mul hq3cont)
  have hL1explicit : ContinuousOn
      (fun u => min (γ ^ 2 * Real.rpow (q1 u) (γ - 1))
        (γ * Real.rpow (q1 u) (γ - 2) * (1 - γ + γ * q1 u))) interval := by
    exact ContinuousOn.min_comp (hconstγ2.mul hq1m1)
      ((hconstγ.mul hq1m2).mul hlinear1)
  have hL2explicit : ContinuousOn
      (fun u => min (γ ^ 2 * Real.rpow (q2 u) (γ - 1))
        (γ * Real.rpow (q2 u) (γ - 2) * (1 - γ + γ * q2 u))) interval := by
    exact ContinuousOn.min_comp (hconstγ2.mul hq2m1)
      ((hconstγ.mul hq2m2).mul hlinear2)
  have hL3explicit : ContinuousOn
      (fun u => min (γ ^ 2 * Real.rpow (q3 u) (γ - 1))
        (γ * Real.rpow (q3 u) (γ - 2) * (1 - γ + γ * q3 u))) interval := by
    exact ContinuousOn.min_comp (hconstγ2.mul hq3m1)
      ((hconstγ.mul hq3m2).mul hlinear3)
  have hL1cont : ContinuousOn (fun u => powerWeightL γ (q1 u)) interval :=
    hL1explicit.congr (by
      intro u hu
      exact powerWeightL_formula γ (q1 u) (hq1pos u hu))
  have hL2cont : ContinuousOn (fun u => powerWeightL γ (q2 u)) interval :=
    hL2explicit.congr (by
      intro u hu
      exact powerWeightL_formula γ (q2 u) (hq2pos u hu))
  have hL3cont : ContinuousOn (fun u => powerWeightL γ (q3 u)) interval :=
    hL3explicit.congr (by
      intro u hu
      exact powerWeightL_formula γ (q3 u) (hq3pos u hu))
  have hLmincont : ContinuousOn
      (fun u => min (powerWeightL γ (q1 u))
        (min (powerWeightL γ (q2 u)) (powerWeightL γ (q3 u)))) interval :=
    ContinuousOn.min_comp hL1cont (ContinuousOn.min_comp hL2cont hL3cont)
  have hconstFactor : ContinuousOn (fun _ : ℝ => 1 - τ * η) interval :=
    continuousOn_const
  have hIntegrandCont : ContinuousOn
      (fun u => comparisonPathLIntegrand τ η γ ρ z u) interval := by
    change ContinuousOn
      (fun u => X u * (1 - τ * η) *
        min (powerWeightL γ (q1 u))
          (min (powerWeightL γ (q2 u)) (powerWeightL γ (q3 u)))) interval
    exact (hXcont.mul hconstFactor).mul hLmincont
  have hrawcont :
      ContinuousOn
        (fun u => comparisonFDerivativeRaw τ ρ η γ (X u) (Y u)) interval := by
    unfold comparisonFDerivativeRaw
    simp only [dQ1Own, dQ2Own, dQ3Own, comparisonShift1, comparisonShift2,
      comparisonShift3, comparisonTheta1, comparisonTheta2, comparisonTheta3]
    fun_prop
  have hderivEq : ∀ u ∈ interval,
      deriv (fun v : ℝ => comparisonF τ ρ η γ z v) u =
        comparisonFDerivativeRaw τ ρ η γ (X u) (Y u) := by
    intro u hu
    have hp := hpath u hu
    exact (comparisonF_hasDerivAt_actual_path τ ρ η γ z u hρ hη
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).deriv
  have hderivcont : ContinuousOn
      (fun u => deriv (fun v : ℝ => comparisonF τ ρ η γ z v) u) interval :=
    hrawcont.congr hderivEq
  have hderivInt :
      IntervalIntegrable
        (fun u => deriv (fun v : ℝ => comparisonF τ ρ η γ z v) u)
        MeasureTheory.volume 0 s :=
    hderivcont.intervalIntegrable_of_Icc (by linarith)
  have hIntegrandInt :
      IntervalIntegrable
        (fun u => comparisonPathLIntegrand τ η γ ρ z u) MeasureTheory.volume 0 s :=
    hIntegrandCont.intervalIntegrable_of_Icc (by linarith)
  have hnegInt : IntervalIntegrable
      (fun u => -comparisonPathLIntegrand τ η γ ρ z u) MeasureTheory.volume 0 s :=
    hIntegrandInt.neg
  have hderivBound : ∀ u ∈ interval,
      deriv (fun v : ℝ => comparisonF τ ρ η γ z v) u ≤
        -comparisonPathLIntegrand τ η γ ρ z u := by
    intro u hu
    have hp := hpath u hu
    simpa [comparisonPathLIntegrand] using
      comparisonF_deriv_le_quantitative τ ρ η γ z u hτ hτ1 hρ hρ1
        hη hη1 hγ hγ1 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hmono := intervalIntegral.integral_mono_on
    (by linarith : (0 : ℝ) ≤ s) hderivInt hnegInt hderivBound
  have hdiff : ∀ u ∈ uIcc (0 : ℝ) s,
      DifferentiableAt ℝ (fun v : ℝ => comparisonF τ ρ η γ z v) u := by
    intro u hu
    have hu' : u ∈ interval := by
      simpa [interval, uIcc_of_le hs] using hu
    have hp := hpath u hu'
    exact (comparisonF_hasDerivAt_actual_path τ ρ η γ z u hρ hη
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).differentiableAt
  have hFTC := intervalIntegral.integral_deriv_eq_sub hdiff hderivInt
  rw [hFTC] at hmono
  rw [intervalIntegral.integral_neg] at hmono
  have h0mem : (0 : ℝ) ∈ interval := by
    change (0 : ℝ) ∈ Icc 0 s
    exact ⟨le_rfl, hs⟩
  have hsmem : s ∈ interval := by
    change s ∈ Icc 0 s
    exact ⟨hs, le_rfl⟩
  have hp0 := hpath 0 h0mem
  have hps := hpath s hsmem
  have hDelta := modelComparisonDeltaOnPath_eq_F_difference
    τ ρ η γ C z s hρ (by
      simpa [comparisonPathX] using hp0.1)
      hps.1 hps.2.2.1
  constructor
  · rw [hDelta]
    linarith
  · exact hIntegrandInt

#print axioms modelComparisonDeltaOnPath_ge_integral

theorem comparisonPath_endpoints_of_positive_pair (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) :
    comparisonPathX (Real.sqrt (x * y)) (Real.log (y / x) / 2) = x ∧
      comparisonPathY (Real.sqrt (x * y)) (Real.log (y / x) / 2) = y := by
  have hratio : 0 < y / x := div_pos hy hx
  let z : ℝ := Real.sqrt (x * y)
  let s : ℝ := Real.log (y / x) / 2
  have hs : s * 2 = Real.log (y / x) := by
    dsimp [s]
    ring
  have hexpsq : Real.exp s ^ 2 = y / x := by
    rw [pow_two, ← Real.exp_add]
    rw [show s + s = Real.log (y / x) by nlinarith [hs]]
    exact Real.exp_log hratio
  have hexp : Real.exp s = Real.sqrt (y / x) := by
    apply (mul_self_inj_of_nonneg (Real.exp_pos s).le (Real.sqrt_nonneg _)).mp
    nlinarith [hexpsq, Real.sq_sqrt hratio.le]
  have hnegsq : Real.exp (-s) ^ 2 = x / y := by
    rw [Real.exp_neg, inv_pow, hexpsq]
    field_simp
  have hzsq : z ^ 2 = x * y := by
    dsimp [z]
    exact Real.sq_sqrt (mul_nonneg hx.le hy.le)
  have hXsq : (z * Real.exp (-s)) ^ 2 = x ^ 2 := by
    rw [mul_pow, hzsq, hnegsq]
    field_simp
  have hX : z * Real.exp (-s) = x :=
    (mul_self_inj_of_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) hx.le).mp
      (by simpa [pow_two] using hXsq)
  have hYsq : (z * Real.exp s) ^ 2 = y ^ 2 := by
    rw [mul_pow, hzsq, hexpsq]
    field_simp
  have hY : z * Real.exp s = y :=
    (mul_self_inj_of_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) hy.le).mp
      (by simpa [pow_two] using hYsq)
  constructor
  · simpa [comparisonPathX, z, s] using hX
  · simpa [comparisonPathY, z, s] using hY

#print axioms comparisonPath_endpoints_of_positive_pair

theorem modelComparisonDelta_ge_integral
    (τ ρ η γ C x y : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hx : 0 < x) (hxy : x < y) (hy1 : y ≤ 1) :
    x * modelIncentive τ ρ η γ C x y -
        diagonalDirection τ ρ η γ C (Real.sqrt (x * y)) ≥
      ∫ u in (0 : ℝ)..(Real.log (y / x) / 2),
        comparisonPathLIntegrand τ η γ ρ (Real.sqrt (x * y)) u ∧
      0 < ∫ u in (0 : ℝ)..(Real.log (y / x) / 2),
        comparisonPathLIntegrand τ η γ ρ (Real.sqrt (x * y)) u := by
  let z : ℝ := Real.sqrt (x * y)
  let s : ℝ := Real.log (y / x) / 2
  have hy : 0 < y := lt_trans hx hxy
  have hs : 0 < s := by
    dsimp [s]
    have hratio : 1 < y / x := (one_lt_div hx).2 hxy
    exact div_pos (Real.log_pos hratio) (by norm_num)
  have hz : 0 < z := by
    dsimp [z]
    exact Real.sqrt_pos.2 (mul_pos hx hy)
  have hz_y : z < y := by
    dsimp [z]
    apply (Real.sqrt_lt (mul_nonneg hx.le hy.le) hy.le).2
    nlinarith [mul_pos (sub_pos.mpr hxy) hy]
  have hEndpoints := comparisonPath_endpoints_of_positive_pair x y hx hy
  have hpath : ∀ u ∈ Icc (0 : ℝ) s,
      0 < comparisonPathX z u ∧
        comparisonPathX z u < 1 ∧
          0 < comparisonPathY z u ∧ comparisonPathY z u ≤ 1 := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hus : u ≤ s := hu.2
    have hXpos : 0 < comparisonPathX z u := by
      unfold comparisonPathX
      exact mul_pos hz (Real.exp_pos _)
    have hYpos : 0 < comparisonPathY z u := by
      unfold comparisonPathY
      exact mul_pos hz (Real.exp_pos _)
    have hExpX : Real.exp (-u) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hXleZ : comparisonPathX z u ≤ z := by
      unfold comparisonPathX
      simpa using mul_le_mul_of_nonneg_left hExpX hz.le
    have hXlt : comparisonPathX z u < 1 :=
      lt_of_le_of_lt hXleZ (hz_y.trans_le hy1)
    have hExpY : Real.exp u ≤ Real.exp s :=
      Real.exp_le_exp.mpr hus
    have hYle : comparisonPathY z u ≤ y := by
      rw [← hEndpoints.2]
      unfold comparisonPathY
      exact mul_le_mul_of_nonneg_left hExpY hz.le
    exact ⟨hXpos, hXlt, hYpos, hYle.trans hy1⟩
  have hcore := modelComparisonDeltaOnPath_ge_integral
    τ ρ η γ C z s hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hs.le hpath
  have hDelta :
      modelComparisonDeltaOnPath τ ρ η γ C z s =
        x * modelIncentive τ ρ η γ C x y -
          diagonalDirection τ ρ η γ C z := by
    simp [modelComparisonDeltaOnPath, z, s, hEndpoints.1, hEndpoints.2]
  have hcoreBound := hcore.1
  rw [hDelta] at hcoreBound
  have hFactor : 0 < 1 - τ * η := by
    have hτη : τ * η ≤ 1 / 2 := by
      calc
        τ * η ≤ τ * 1 := mul_le_mul_of_nonneg_left hη1 hτ
        _ = τ := by ring
        _ ≤ 1 / 2 := hτ1
    linarith
  let lower : ℝ := x * (1 - τ * η) * γ ^ 2
  have hlower : 0 < lower := by
    dsimp [lower]
    exact mul_pos (mul_pos hx hFactor) (sq_pos_of_pos hγ)
  have hIntegrandLower : ∀ u ∈ Icc (0 : ℝ) s,
      lower ≤ comparisonPathLIntegrand τ η γ ρ z u := by
    intro u hu
    have hp := hpath u hu
    have hXlower : x ≤ comparisonPathX z u := by
      calc
        x = comparisonPathX z s := hEndpoints.1.symm
        _ ≤ comparisonPathX z u := by
          unfold comparisonPathX
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [hu.2])) hz.le
    have hq1bounds := Q1_unit_interval ρ η (comparisonPathX z u)
      (comparisonPathY z u) hρ.le hρ1 hη hη1 hp.1.le
      (le_of_lt hp.2.1) hp.2.2.1.le hp.2.2.2
    have hq2bounds := Q2_unit_interval ρ η (comparisonPathX z u)
      (comparisonPathY z u) hρ.le hρ1 hη hη1 hp.1.le
      (le_of_lt hp.2.1) hp.2.2.1.le hp.2.2.2
    have hq3bounds := Q3_unit_interval ρ η (comparisonPathX z u)
      (comparisonPathY z u) hρ.le hρ1 hp.1.le
      (le_of_lt hp.2.1) hp.2.2.1.le hp.2.2.2
    have hq1pos := Q1_pos_y_le_one ρ η (comparisonPathX z u)
      (comparisonPathY z u) hρ hη hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    have hq2pos := Q2_pos_y_le_one ρ η (comparisonPathX z u)
      (comparisonPathY z u) hρ hη hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    have hq3pos := Q3_pos_y_le_one ρ η (comparisonPathX z u)
      (comparisonPathY z u) hρ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    have hL1 := powerWeightL_lower_bound γ
      (Q1 ρ η (comparisonPathX z u) (comparisonPathY z u)) 1
      hγ hγ1 hq1pos (by norm_num) hq1bounds.2 (by norm_num)
    have hL2 := powerWeightL_lower_bound γ
      (Q2 ρ η (comparisonPathX z u) (comparisonPathY z u)) 1
      hγ hγ1 hq2pos (by norm_num) hq2bounds.2 (by norm_num)
    have hL3 := powerWeightL_lower_bound γ
      (Q3 ρ η (comparisonPathX z u) (comparisonPathY z u)) 1
      hγ hγ1 hq3pos (by norm_num) hq3bounds.2 (by norm_num)
    have hLmin : γ ^ 2 ≤
        min (powerWeightL γ (Q1 ρ η (comparisonPathX z u) (comparisonPathY z u)))
          (min (powerWeightL γ (Q2 ρ η (comparisonPathX z u) (comparisonPathY z u)))
            (powerWeightL γ (Q3 ρ η (comparisonPathX z u) (comparisonPathY z u)))) := by
      apply le_min
      · simpa using hL1.1
      · apply le_min
        · simpa using hL2.1
        · simpa using hL3.1
    have hXfactor : x * (1 - τ * η) ≤
        comparisonPathX z u * (1 - τ * η) :=
      mul_le_mul_of_nonneg_right hXlower hFactor.le
    calc
      lower = (x * (1 - τ * η)) * γ ^ 2 := by rfl
      _ ≤ (comparisonPathX z u * (1 - τ * η)) * γ ^ 2 :=
        mul_le_mul_of_nonneg_right hXfactor (sq_nonneg γ)
      _ ≤ (comparisonPathX z u * (1 - τ * η)) *
          min (powerWeightL γ (Q1 ρ η (comparisonPathX z u) (comparisonPathY z u)))
            (min (powerWeightL γ (Q2 ρ η (comparisonPathX z u) (comparisonPathY z u)))
              (powerWeightL γ (Q3 ρ η (comparisonPathX z u) (comparisonPathY z u)))) :=
        mul_le_mul_of_nonneg_left hLmin
          (mul_nonneg (le_trans hx.le hXlower) hFactor.le)
      _ = comparisonPathLIntegrand τ η γ ρ z u := by
        simp [comparisonPathLIntegrand]
  have hconstantInt :
      IntervalIntegrable (fun _ : ℝ => lower) MeasureTheory.volume 0 s :=
    intervalIntegrable_const
  have hIntLower := intervalIntegral.integral_mono_on hs.le
    hconstantInt hcore.2 hIntegrandLower
  have hconstantPos : 0 < ∫ u in (0 : ℝ)..s, (fun _ : ℝ => lower) u := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    exact mul_pos hs hlower
  constructor
  · simpa [z, s] using hcoreBound
  · exact lt_of_lt_of_le hconstantPos hIntLower

#print axioms modelComparisonDelta_ge_integral

/-- The exact `Rtau` formula is twice continuously differentiable wherever
the diagonal payoff blocks are positive. Positivity is derived below from
the manuscript's primitive parameter bounds. -/
theorem Rtau_contDiffAt (τ ρ η γ z : ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hz : 0 < z) (hz1 : z < 1) :
    ContDiffAt ℝ 2 (fun u : ℝ => Rtau τ ρ η γ u) z := by
  have hq1 : 0 < Q1Diag ρ η z := Q1Diag_pos ρ η z hρ hη hz hz1
  have hq2 : 0 < Q2Diag ρ η z := Q2Diag_pos ρ η z hρ hη hz hz1
  have hq3 : 0 < Q3Diag ρ η z := Q3Diag_pos ρ η z hρ hz
  have hQ1 : ContDiffAt ℝ 2 (fun u : ℝ => Q1Diag ρ η u) z := by
    unfold Q1Diag Q1
    fun_prop
  have hQ2 : ContDiffAt ℝ 2 (fun u : ℝ => Q2Diag ρ η u) z := by
    unfold Q2Diag Q2
    fun_prop
  have hQ3 : ContDiffAt ℝ 2 (fun u : ℝ => Q3Diag ρ η u) z := by
    unfold Q3Diag Q3
    fun_prop
  have hQ1pow : ContDiffAt ℝ 2
      (fun u : ℝ => Real.rpow (Q1Diag ρ η u) (γ - 1)) z := by
    have hpow : ContDiffAt ℝ 2 (fun x : ℝ => x ^ (γ - 1)) (Q1Diag ρ η z) :=
      Real.contDiffAt_rpow_const_of_ne hq1.ne'
    convert hpow.comp z hQ1 using 1 <;> rfl
  have hQ2pow : ContDiffAt ℝ 2
      (fun u : ℝ => Real.rpow (Q2Diag ρ η u) (γ - 1)) z := by
    have hpow : ContDiffAt ℝ 2 (fun x : ℝ => x ^ (γ - 1)) (Q2Diag ρ η z) :=
      Real.contDiffAt_rpow_const_of_ne hq2.ne'
    convert hpow.comp z hQ2 using 1 <;> rfl
  have hQ3pow : ContDiffAt ℝ 2
      (fun u : ℝ => Real.rpow (Q3Diag ρ η u) (γ - 1)) z := by
    have hpow : ContDiffAt ℝ 2 (fun x : ℝ => x ^ (γ - 1)) (Q3Diag ρ η z) :=
      Real.contDiffAt_rpow_const_of_ne hq3.ne'
    convert hpow.comp z hQ3 using 1 <;> rfl
  have hzpow : ContDiffAt ℝ 2
      (fun u : ℝ => Real.rpow u (1 - 2 * γ)) z := by
    have hpow : ContDiffAt ℝ 2 (fun x : ℝ => x ^ (1 - 2 * γ)) z :=
      Real.contDiffAt_rpow_const_of_ne hz.ne'
    convert hpow using 1 <;> rfl
  have hterm₁ : ContDiffAt ℝ 2
      (fun u : ℝ => τ * Real.rpow (Q1Diag ρ η u) (γ - 1) *
        dQ1Diag ρ η u) z := by
    have hconst : ContDiffAt ℝ 2 (fun _ : ℝ => τ) z := contDiffAt_const
    have hd : ContDiffAt ℝ 2 (fun u : ℝ => dQ1Diag ρ η u) z := by
      unfold dQ1Diag
      fun_prop
    exact (hconst.mul hQ1pow).mul hd
  have hterm₂ : ContDiffAt ℝ 2
      (fun u : ℝ => (1 - 2 * τ) * Real.rpow (Q2Diag ρ η u) (γ - 1) *
        dQ2Diag ρ η u) z := by
    have hconst : ContDiffAt ℝ 2 (fun _ : ℝ => 1 - 2 * τ) z := contDiffAt_const
    have hd : ContDiffAt ℝ 2 (fun u : ℝ => dQ2Diag ρ η u) z := by
      unfold dQ2Diag
      fun_prop
    exact (hconst.mul hQ2pow).mul hd
  have hterm₃ : ContDiffAt ℝ 2
      (fun u : ℝ => τ * Real.rpow (Q3Diag ρ η u) (γ - 1) *
        dQ3Diag ρ u) z := by
    have hconst : ContDiffAt ℝ 2 (fun _ : ℝ => τ) z := contDiffAt_const
    have hd : ContDiffAt ℝ 2 (fun u : ℝ => dQ3Diag ρ u) z := by
      unfold dQ3Diag
      fun_prop
    exact (hconst.mul hQ3pow).mul hd
  have hsum : ContDiffAt ℝ 2
      (fun u : ℝ =>
        τ * Real.rpow (Q1Diag ρ η u) (γ - 1) * dQ1Diag ρ η u +
          (1 - 2 * τ) * Real.rpow (Q2Diag ρ η u) (γ - 1) * dQ2Diag ρ η u +
          τ * Real.rpow (Q3Diag ρ η u) (γ - 1) * dQ3Diag ρ u) z :=
    (hterm₁.add hterm₂).add hterm₃
  have hquot : ContDiffAt ℝ 2
      (fun u : ℝ => Real.rpow u (1 - 2 * γ) / Real.rpow ρ γ) z :=
    hzpow.div_const (Real.rpow ρ γ)
  unfold Rtau
  exact hquot.neg.mul hsum

/-- Local regularity of the manuscript's actual `Rtau` function on the
open probability interval, with no restriction `eta > 0`. -/
theorem Rtau_contDiffOn (τ ρ η γ : ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) :
    ContDiffOn ℝ 2 (fun z : ℝ => Rtau τ ρ η γ z) (Ioo 0 1) := by
  intro z hz
  exact (Rtau_contDiffAt τ ρ η γ z hρ hη hz.1 hz.2).contDiffWithinAt

/-- The curvature parameter `b = -Rtau''(zbar)/2` in Assumption 10.2. -/
noncomputable def ghostCurvature (τ ρ η γ zbar : ℝ) : ℝ :=
  -deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) zbar / 2

/-- Exact simple-ghost hypotheses from Assumption 10.2. The strict global
maximum is stated on `[m0,1]` with its unique maximizer `zbar`. -/
structure SimpleGhost (τ ρ η γ m₀ zbar m₁ : ℝ) : Prop where
  m₀_pos : 0 < m₀
  m₀_lt_zbar : m₀ < zbar
  zbar_lt_m₁ : zbar < m₁
  m₁_lt_one : m₁ < 1
  strict_max : ∀ z, m₀ ≤ z → z ≤ 1 → z ≠ zbar →
    Rtau τ ρ η γ zbar > Rtau τ ρ η γ z
  curvature_pos : 0 < ghostCurvature τ ρ η γ zbar

/-- Assumption 10.2's `b` is positive and satisfies the exact curvature
identity `Rtau''(zbar) = -2b`. -/
theorem simpleGhost_curvature_identity
    (τ ρ η γ m₀ zbar m₁ : ℝ)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) zbar =
        -2 * ghostCurvature τ ρ η γ zbar ∧
      0 < ghostCurvature τ ρ η γ zbar := by
  constructor
  · unfold ghostCurvature
    ring
  · exact hghost.curvature_pos

/-- The model-to-direction identity specialized to the full standing
parameter assumptions, the manuscript's simple-ghost assumption, and `(Ls)`.
Those latter assumptions are context for Section 10.2; the algebraic identity
itself needs only `ρ > 0` and `z > 0`. -/
theorem modelIncentive_diagonal_direction_under_manuscript_assumptions
    (G S L lam ρ η τ γ m₀ zbar m₁ z : ℝ)
    (_hGS : S < G) (_hS : 0 < S) (_hL : 0 < L)
    (hρ₀ : 0 < ρ) (_hρ₁ : ρ < 1)
    (_hη₀ : 0 ≤ η) (_hη₁ : η ≤ 1)
    (_hτ₀ : 0 ≤ τ) (_hτ₁ : τ ≤ 1 / 2)
    (_hlam : 0 < lam)
    (_hγ₀ : 0 < γ) (_hγ₁ : γ ≤ 1)
    (_hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (_hLs : LsCondition (powerWeight γ))
    (hz₀ : 0 < z) (_hz₁ : z < 1) :
    z * modelIncentive τ ρ η γ
        (primitiveC G S L lam ρ γ) z z =
      diagonalDirection τ ρ η γ
        (primitiveC G S L lam ρ γ) z := by
  exact modelIncentive_diagonal_direction τ ρ η γ
    (primitiveC G S L lam ρ γ) z hρ₀ hz₀

/-- The strict interior maximum in Assumption 10.2 forces the actual first
derivative of `Rtau` to vanish at `zbar`. -/
theorem simpleGhost_Rtau_deriv_eq_zero
    (τ ρ η γ m₀ zbar m₁ : ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    deriv (fun z : ℝ => Rtau τ ρ η γ z) zbar = 0 := by
  let f : ℝ → ℝ := fun z => Rtau τ ρ η γ z
  have hregular : ContDiffAt ℝ 2 f zbar := by
    exact Rtau_contDiffAt τ ρ η γ zbar hρ hη
      (lt_trans hghost.m₀_pos hghost.m₀_lt_zbar)
      (hghost.zbar_lt_m₁.trans hghost.m₁_lt_one)
  have hlocal : IsLocalMax f zbar := by
    change ∀ᶠ z in 𝓝 zbar, f z ≤ f zbar
    filter_upwards [Ioo_mem_nhds hghost.m₀_lt_zbar hghost.zbar_lt_m₁] with z hz
    by_cases hEq : z = zbar
    · simp [hEq]
    · exact le_of_lt (hghost.strict_max z (le_of_lt hz.1)
        (le_trans (le_of_lt hz.2) hghost.m₁_lt_one.le) hEq)
  have hhas : HasDerivAt f (deriv f zbar) zbar :=
    (hregular.differentiableAt (by norm_num)).hasDerivAt
  have hzero := hlocal.hasDerivAt_eq_zero hhas
  simpa [f] using hzero

/-- The exact simple-ghost curvature and the derived C² regularity imply a
nontrivial neighborhood on which `Rtau''` is negative. The radius is also
chosen so the doubled window stays inside `(m0,m1)`, as required in Section
10.2. -/
theorem simpleGhost_local_concavity
    (τ ρ η γ m₀ zbar m₁ : ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    ∃ r₀ > 0, m₀ < zbar - 2 * r₀ ∧ zbar + 2 * r₀ < m₁ ∧
      ∀ u, |u - zbar| ≤ 2 * r₀ →
        deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) u < 0 := by
  let f : ℝ → ℝ := fun z => Rtau τ ρ η γ z
  let b := ghostCurvature τ ρ η γ zbar
  have hregular : ContDiffAt ℝ 2 f zbar := by
    exact Rtau_contDiffAt τ ρ η γ zbar hρ hη
      (lt_trans hghost.m₀_pos hghost.m₀_lt_zbar)
      (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)
  have hderiv₁ : ContDiffAt ℝ 1 (deriv f) zbar :=
    hregular.derivWithin (by norm_num)
  have hderiv₂ : ContDiffAt ℝ 0 (deriv (deriv f)) zbar :=
    hderiv₁.derivWithin (by norm_num)
  have hcont : ContinuousAt (deriv (deriv f)) zbar := hderiv₂.continuousAt
  have hb : 0 < b := hghost.curvature_pos
  have hcurv : deriv (deriv f) zbar = -2 * b := by
    dsimp [b, ghostCurvature]
    ring
  have hclose : ∀ᶠ u in 𝓝 zbar,
      |deriv (deriv f) u - deriv (deriv f) zbar| < b := by
    have hball := hcont.tendsto.eventually (Metric.ball_mem_nhds _ hb)
    filter_upwards [hball] with u hu
    simpa [Real.dist_eq] using hu
  have hnegative : ∀ᶠ u in 𝓝 zbar, deriv (deriv f) u < 0 := by
    filter_upwards [hclose] with u hu
    have hu' := (abs_lt.mp hu).2
    rw [hcurv] at hu'
    nlinarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnegative
  let r₀ := min (δ / 4) (min ((zbar - m₀) / 4) ((m₁ - zbar) / 4))
  have hleftpos : 0 < zbar - m₀ := sub_pos.mpr hghost.m₀_lt_zbar
  have hrightpos : 0 < m₁ - zbar := sub_pos.mpr hghost.zbar_lt_m₁
  have hr₀ : 0 < r₀ := by
    dsimp [r₀]
    positivity
  have hrδ : 2 * r₀ < δ := by
    dsimp [r₀]
    have hle : min (δ / 4) (min ((zbar - m₀) / 4) ((m₁ - zbar) / 4)) ≤ δ / 4 :=
      min_le_left _ _
    nlinarith
  have hrleft : m₀ < zbar - 2 * r₀ := by
    dsimp [r₀]
    have hle : min (δ / 4) (min ((zbar - m₀) / 4) ((m₁ - zbar) / 4)) ≤
        (zbar - m₀) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    nlinarith [hghost.m₀_lt_zbar]
  have hrright : zbar + 2 * r₀ < m₁ := by
    dsimp [r₀]
    have hle : min (δ / 4) (min ((zbar - m₀) / 4) ((m₁ - zbar) / 4)) ≤
        (m₁ - zbar) / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
    nlinarith [hghost.zbar_lt_m₁]
  refine ⟨r₀, hr₀, hrleft, hrright, ?_⟩
  intro u hu
  apply hball
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hu hrδ

/-- The magnitude of the second derivative of the manuscript's actual
`Rtau` function. -/
noncomputable def RtauCurvatureMagnitude
    (τ ρ η γ u : ℝ) : ℝ :=
  |deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) u|

/-- Manuscript coefficient `b_r^- = (1/2) min_{|u-zbar|≤r} |Rtau''(u)|`.
The infimum agrees with the minimum because the window is compact and the
curvature magnitude is continuous there. -/
noncomputable def RtauBminus
    (τ ρ η γ zbar r : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    sInf (RtauCurvatureMagnitude τ ρ η γ ''
      Icc (zbar - r) (zbar + r))

/-- Manuscript coefficient `b_r^+ = (1/2) max_{|u-zbar|≤r} |Rtau''(u)|`.
The supremum agrees with the maximum because the window is compact and the
curvature magnitude is continuous there. -/
noncomputable def RtauBplus
    (τ ρ η γ zbar r : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    sSup (RtauCurvatureMagnitude τ ρ η γ ''
      Icc (zbar - r) (zbar + r))

/-- The manuscript's radius condition `|u-zbar|≤r` is exactly the closed
interval used in the compact-window coefficient definitions. -/
theorem mem_Rtau_radius_window_iff
    (zbar r u : ℝ) :
    u ∈ Icc (zbar - r) (zbar + r) ↔ |u - zbar| ≤ r := by
  rw [mem_Icc, abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

/-- The curvature parameter in Assumption 10.2 is exactly
`b = -Rtau''(zbar)/2`. -/
theorem ghostCurvature_eq_neg_half_Rtau_second
    (τ ρ η γ zbar : ℝ) :
    ghostCurvature τ ρ η γ zbar =
      -deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) zbar / 2 := by
  rfl

/-- Continuity of the actual curvature magnitude on any closed interval
contained in the interior probability domain. -/
theorem RtauCurvatureMagnitude_continuousOn
    (τ ρ η γ a b : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hwindow : Icc a b ⊆ Ioo 0 1) :
    ContinuousOn (RtauCurvatureMagnitude τ ρ η γ) (Icc a b) := by
  have hsecond : ContinuousOn
      (deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z))) (Icc a b) :=
    continuousOn_of_forall_continuousAt fun u hu => by
      have hu' := hwindow hu
      have hregular := Rtau_contDiffAt τ ρ η γ u hρ hη hu'.1 hu'.2
      have hderiv₁ : ContDiffAt ℝ 1
          (deriv (fun z : ℝ => Rtau τ ρ η γ z)) u :=
        hregular.derivWithin (by norm_num)
      have hderiv₂ : ContDiffAt ℝ 0
          (deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z))) u :=
        hderiv₁.derivWithin (by norm_num)
      exact hderiv₂.continuousAt
  exact hsecond.abs

/-- The compact-window extrema in the manuscript definitions bound every
curvature value on that window. -/
theorem Rtau_curvature_bounds_by_coefficients
    (τ ρ η γ zbar r : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hwindow : Icc (zbar - r) (zbar + r) ⊆ Ioo 0 1)
    (u : ℝ) (hu : u ∈ Icc (zbar - r) (zbar + r)) :
    2 * RtauBminus τ ρ η γ zbar r ≤
        RtauCurvatureMagnitude τ ρ η γ u ∧
      RtauCurvatureMagnitude τ ρ η γ u ≤
        2 * RtauBplus τ ρ η γ zbar r := by
  let values := RtauCurvatureMagnitude τ ρ η γ ''
    Icc (zbar - r) (zbar + r)
  have hnonempty : values.Nonempty := by
    exact ⟨RtauCurvatureMagnitude τ ρ η γ u, ⟨u, hu, rfl⟩⟩
  have hbelow : BddBelow values := by
    refine ⟨0, ?_⟩
    rintro x ⟨v, hv, rfl⟩
    exact abs_nonneg _
  have hcont := RtauCurvatureMagnitude_continuousOn
    τ ρ η γ (zbar - r) (zbar + r) hρ hη hwindow
  have habove : BddAbove values := by
    dsimp [values]
    exact isCompact_Icc.bddAbove_image hcont
  have hval : RtauCurvatureMagnitude τ ρ η γ u ∈ values :=
    ⟨u, hu, rfl⟩
  constructor
  · have hinf := csInf_le hbelow hval
    dsimp [RtauBminus]
    nlinarith
  · have hsup := le_csSup habove hval
    dsimp [RtauBplus]
    nlinarith

/-- For every radius whose closed window stays inside `(0,1)`, the
manuscript's curvature extrema are attained. Thus the infimum and supremum
used in the definitions are exactly the stated minimum and maximum. -/
theorem Rtau_curvature_coefficients_attained
    (τ ρ η γ zbar r : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hr : 0 ≤ r)
    (hwindow : Icc (zbar - r) (zbar + r) ⊆ Ioo 0 1) :
    ∃ u v, u ∈ Icc (zbar - r) (zbar + r) ∧
      v ∈ Icc (zbar - r) (zbar + r) ∧
      RtauBminus τ ρ η γ zbar r =
        (1 / 2 : ℝ) * RtauCurvatureMagnitude τ ρ η γ u ∧
      RtauBplus τ ρ η γ zbar r =
        (1 / 2 : ℝ) * RtauCurvatureMagnitude τ ρ η γ v := by
  let window := Icc (zbar - r) (zbar + r)
  let magnitude := RtauCurvatureMagnitude τ ρ η γ
  let values := magnitude '' window
  have hnonempty : window.Nonempty :=
    ⟨zbar, ⟨by linarith, by linarith⟩⟩
  have hcont :=
    RtauCurvatureMagnitude_continuousOn τ ρ η γ
      (zbar - r) (zbar + r) hρ hη hwindow
  obtain ⟨u, hu, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hnonempty hcont
  obtain ⟨v, hv, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn hnonempty hcont
  have hvalues : values.Nonempty :=
    ⟨magnitude zbar, ⟨zbar, ⟨by linarith, by linarith⟩, rfl⟩⟩
  have hbelow : BddBelow values := by
    refine ⟨0, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    exact abs_nonneg _
  have habove : BddAbove values :=
    isCompact_Icc.bddAbove_image hcont
  have hinf : sInf values = magnitude u := by
    apply le_antisymm
    · exact csInf_le hbelow ⟨u, hu, rfl⟩
    · apply le_csInf hvalues
      rintro x ⟨y, hy, rfl⟩
      exact hmin hy
  have hsup : sSup values = magnitude v := by
    apply le_antisymm
    · apply csSup_le hvalues
      rintro x ⟨y, hy, rfl⟩
      exact hmax hy
    · exact le_csSup habove ⟨v, hv, rfl⟩
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · simpa [RtauBminus, values, magnitude, window] using
      congrArg (fun x : ℝ => (1 / 2 : ℝ) * x) hinf
  · simpa [RtauBplus, values, magnitude, window] using
      congrArg (fun x : ℝ => (1 / 2 : ℝ) * x) hsup

/-- Lagrange's exact second-order remainder when the first derivative
vanishes at the base point. The derivative hypotheses are on the actual
closed segment between the two points. -/
theorem taylor_remainder_lagrange
    (f : ℝ → ℝ) (x₀ x : ℝ)
    (hf : ContDiffOn ℝ 1 f (uIcc x₀ x))
    (hf' : DifferentiableOn ℝ
      (iteratedDerivWithin 1 f (uIcc x₀ x)) (uIoo x₀ x))
    (hfirst : iteratedDerivWithin 1 f (uIcc x₀ x) x₀ = 0)
    (hx : x₀ ≠ x) :
    ∃ ξ ∈ uIoo x₀ x,
      f x - f x₀ =
        iteratedDerivWithin 2 f (uIcc x₀ x) ξ * (x - x₀) ^ 2 / 2 := by
  have hTaylor := taylor_mean_remainder_lagrange hx hf hf'
  rcases hTaylor with ⟨ξ, hξ, hξeq⟩
  have hbase : taylorWithinEval f 1 (uIcc x₀ x) x₀ x = f x₀ := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp [hfirst]
  refine ⟨ξ, hξ, ?_⟩
  rw [hbase] at hξeq
  simpa using hξeq

/-- A uniform second-derivative bound gives the corresponding absolute
quadratic Taylor estimate. -/
theorem taylor_remainder_abs_bound
    (f : ℝ → ℝ) (x₀ x M : ℝ)
    (hf : ContDiffOn ℝ 1 f (uIcc x₀ x))
    (hf' : DifferentiableOn ℝ
      (iteratedDerivWithin 1 f (uIcc x₀ x)) (uIoo x₀ x))
    (hfirst : iteratedDerivWithin 1 f (uIcc x₀ x) x₀ = 0)
    (hM : ∀ ξ ∈ uIcc x₀ x,
      |iteratedDerivWithin 2 f (uIcc x₀ x) ξ| ≤ M)
    (hx : x₀ ≠ x) :
    |f x - f x₀| ≤ M / 2 * (x - x₀) ^ 2 := by
  obtain ⟨ξ, hξ, hrem⟩ :=
    taylor_remainder_lagrange f x₀ x hf hf' hfirst hx
  have hξbound := hM ξ (uIoo_subset_uIcc_self hξ)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hξbound
  have hsq : 0 ≤ (x - x₀) ^ 2 := sq_nonneg _
  calc
    |f x - f x₀| =
        |iteratedDerivWithin 2 f (uIcc x₀ x) ξ| *
          ((x - x₀) ^ 2 / 2) := by
          rw [hrem, abs_div, abs_mul, abs_of_nonneg hsq,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
    _ ≤ M * ((x - x₀) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hξbound (by positivity)
    _ = M / 2 * (x - x₀) ^ 2 := by ring

/-- Signed Lagrange bounds. On a window where the second derivative is
negative, the lower and upper curvature bounds give exactly the two
quadratic comparisons used to define `b⁻ᵣ` and `b⁺ᵣ`. -/
theorem taylor_remainder_signed_bounds
    (f : ℝ → ℝ) (x₀ x bminus bplus : ℝ)
    (hf : ContDiffOn ℝ 1 f (uIcc x₀ x))
    (hf' : DifferentiableOn ℝ
      (iteratedDerivWithin 1 f (uIcc x₀ x)) (uIoo x₀ x))
    (hfirst : iteratedDerivWithin 1 f (uIcc x₀ x) x₀ = 0)
    (hsecond : ∀ ξ ∈ uIcc x₀ x,
      -2 * bplus ≤ iteratedDerivWithin 2 f (uIcc x₀ x) ξ ∧
      iteratedDerivWithin 2 f (uIcc x₀ x) ξ ≤ -2 * bminus)
    (hx : x₀ ≠ x) :
    -bplus * (x - x₀) ^ 2 ≤ f x - f x₀ ∧
      f x - f x₀ ≤ -bminus * (x - x₀) ^ 2 := by
  obtain ⟨ξ, hξ, hrem⟩ :=
    taylor_remainder_lagrange f x₀ x hf hf' hfirst hx
  have hξbounds := hsecond ξ (uIoo_subset_uIcc_self hξ)
  have hsq : 0 ≤ (x - x₀) ^ 2 := sq_nonneg _
  constructor
  · rw [hrem]
    nlinarith [mul_le_mul_of_nonneg_right hξbounds.1 hsq]
  · rw [hrem]
    nlinarith [mul_le_mul_of_nonneg_right hξbounds.2 hsq]

/-- The actual manuscript `Rtau` obeys the two local quadratic Taylor
bounds, with the exact half-minimum and half-maximum curvature coefficients
on the radius-`r` window. -/
theorem simpleGhost_Rtau_taylor_bounds
    (τ ρ η γ m₀ zbar m₁ : ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    ∃ r₀ > 0, m₀ < zbar - 2 * r₀ ∧ zbar + 2 * r₀ < m₁ ∧
      ∀ r, 0 < r → r ≤ r₀ →
        ∀ z, zbar - r ≤ z → z ≤ zbar + r →
          RtauBminus τ ρ η γ zbar r * (z - zbar) ^ 2 ≤
              Rtau τ ρ η γ zbar - Rtau τ ρ η γ z ∧
            Rtau τ ρ η γ zbar - Rtau τ ρ η γ z ≤
              RtauBplus τ ρ η γ zbar r * (z - zbar) ^ 2 := by
  obtain ⟨r₀, hr₀, hleft, hright, hconcave⟩ :=
    simpleGhost_local_concavity τ ρ η γ m₀ zbar m₁ hρ hη hghost
  refine ⟨r₀, hr₀, hleft, hright, ?_⟩
  intro r hr hr₀' z hzleft hzright
  have hwindow : Icc (zbar - r) (zbar + r) ⊆ Ioo 0 1 := by
    intro u hu
    constructor
    · have hlow : m₀ < zbar - 2 * r₀ := hleft
      have hm₀ : 0 < m₀ := hghost.m₀_pos
      have hu' : zbar - r ≤ u := hu.1
      linarith
    · have hhigh : zbar + 2 * r₀ < m₁ := hright
      have hm₁ : m₁ < 1 := hghost.m₁_lt_one
      have hu' : u ≤ zbar + r := hu.2
      linarith
  let f : ℝ → ℝ := fun u => Rtau τ ρ η γ u
  have hderivzero : deriv f zbar = 0 := by
    simpa [f] using
      simpleGhost_Rtau_deriv_eq_zero τ ρ η γ m₀ zbar m₁ hρ hη hghost
  by_cases hz : z = zbar
  · subst z
    simp
  · have hsegment :
        uIcc zbar z ⊆ Icc (zbar - r) (zbar + r) := by
      intro u hu
      simp only [uIcc, mem_Icc] at hu
      constructor
      · have hlo : zbar - r ≤ min zbar z :=
          le_min (by linarith) (by linarith)
        exact hlo.trans hu.1
      · have hhi : max zbar z ≤ zbar + r :=
          max_le (by linarith) (by linarith)
        exact hu.2.trans hhi
    have hC2 : ContDiffOn ℝ 2 f (uIcc zbar z) :=
      (Rtau_contDiffOn τ ρ η γ hρ hη).mono (hsegment.trans hwindow)
    have hC1 : ContDiffOn ℝ 1 f (uIcc zbar z) :=
      hC2.of_le (by norm_num)
    have hsUnique : UniqueDiffOn ℝ (uIcc zbar z) :=
      uniqueDiffOn_uIcc (Ne.symm hz)
    have hf' : DifferentiableOn ℝ
        (iteratedDerivWithin 1 f (uIcc zbar z)) (uIoo zbar z) :=
      (hC2.differentiableOn_iteratedDerivWithin (by norm_num) hsUnique).mono
        uIoo_subset_uIcc_self
    have hbarMem : zbar ∈ uIcc zbar z := by
      simp [uIcc]
    have hbarReg : ContDiffAt ℝ 2 f zbar :=
      Rtau_contDiffAt τ ρ η γ zbar hρ hη
        (lt_trans hghost.m₀_pos hghost.m₀_lt_zbar)
        (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)
    have hfirst : iteratedDerivWithin 1 f (uIcc zbar z) zbar = 0 := by
      have hwithinbar :
          iteratedDerivWithin 1 f (uIcc zbar z) zbar =
            iteratedDeriv 1 f zbar :=
        iteratedDerivWithin_eq_iteratedDeriv (n := 1) hsUnique
          (hbarReg.of_le (by norm_num)) hbarMem
      rw [hwithinbar, iteratedDeriv_one]
      exact hderivzero
    have hsecond : ∀ ξ ∈ uIcc zbar z,
        -2 * RtauBplus τ ρ η γ zbar r ≤
            iteratedDerivWithin 2 f (uIcc zbar z) ξ ∧
          iteratedDerivWithin 2 f (uIcc zbar z) ξ ≤
            -2 * RtauBminus τ ρ η γ zbar r := by
      intro ξ hξ
      have hξwindow : ξ ∈ Icc (zbar - r) (zbar + r) :=
        hsegment hξ
      rcases hξwindow with ⟨hξlo, hξhi⟩
      have hξabs : |ξ - zbar| ≤ 2 * r₀ := by
        rw [abs_le]
        constructor <;> linarith
      have hξnegative := hconcave ξ hξabs
      have hξreg : ContDiffAt ℝ 2 f ξ :=
        Rtau_contDiffAt τ ρ η γ ξ hρ hη
          (hwindow ⟨hξlo, hξhi⟩).1 (hwindow ⟨hξlo, hξhi⟩).2
      have hwithin :
          iteratedDerivWithin 2 f (uIcc zbar z) ξ =
            iteratedDeriv 2 f ξ :=
        iteratedDerivWithin_eq_iteratedDeriv (n := 2) hsUnique hξreg hξ
      have hsecond_eq :
          iteratedDerivWithin 2 f (uIcc zbar z) ξ =
            deriv (deriv f) ξ := by
        rw [hwithin]
        simp [iteratedDeriv_succ]
      have hcoeff :=
        Rtau_curvature_bounds_by_coefficients τ ρ η γ zbar r hρ hη
          hwindow ξ ⟨hξlo, hξhi⟩
      have hcoeff' :
          2 * RtauBminus τ ρ η γ zbar r ≤ |deriv (deriv f) ξ| ∧
            |deriv (deriv f) ξ| ≤ 2 * RtauBplus τ ρ η γ zbar r := by
        simpa [RtauCurvatureMagnitude, f] using hcoeff
      rw [abs_of_nonpos hξnegative.le] at hcoeff'
      rw [hsecond_eq]
      constructor <;> nlinarith
    obtain ⟨ξ, hξ, hTaylor⟩ :=
      taylor_remainder_lagrange f zbar z hC1 hf' hfirst (Ne.symm hz)
    have hTaylor' :
        -RtauBplus τ ρ η γ zbar r * (z - zbar) ^ 2 ≤
            Rtau τ ρ η γ z - Rtau τ ρ η γ zbar ∧
          Rtau τ ρ η γ z - Rtau τ ρ η γ zbar ≤
            -RtauBminus τ ρ η γ zbar r * (z - zbar) ^ 2 := by
      have hξbounds := hsecond ξ (uIoo_subset_uIcc_self hξ)
      have hsq : 0 ≤ (z - zbar) ^ 2 := sq_nonneg _
      rw [hTaylor]
      constructor <;> nlinarith [hξbounds.1, hξbounds.2]
    constructor <;> nlinarith [hTaylor'.1, hTaylor'.2]

/-- The magnitude of `Rtau''` is continuous at the ghost point, derived
from the model's `C²` regularity on the interior domain. -/
theorem RtauCurvatureMagnitude_continuousAt
    (τ ρ η γ zbar : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hzbar : 0 < zbar) (hzbar1 : zbar < 1) :
    ContinuousAt (RtauCurvatureMagnitude τ ρ η γ) zbar := by
  have hregular :=
    Rtau_contDiffAt τ ρ η γ zbar hρ hη hzbar hzbar1
  have hderiv₁ : ContDiffAt ℝ 1
      (deriv (fun z : ℝ => Rtau τ ρ η γ z)) zbar :=
    hregular.derivWithin (by norm_num)
  have hderiv₂ : ContDiffAt ℝ 0
      (deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z))) zbar :=
    hderiv₁.derivWithin (by norm_num)
  exact hderiv₂.continuousAt.abs

/-- The radius-window minimum and maximum of `|Rtau''|`, divided by two
as in Theorem 10.3, both converge to the manuscript curvature
`b = -Rtau''(zbar)/2`. -/
theorem simpleGhost_Rtau_curvature_coefficients_tendsto
    (τ ρ η γ m₀ zbar m₁ : ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    Tendsto (fun r => RtauBminus τ ρ η γ zbar r)
        (𝓝[>] (0 : ℝ)) (𝓝 (ghostCurvature τ ρ η γ zbar)) ∧
      Tendsto (fun r => RtauBplus τ ρ η γ zbar r)
        (𝓝[>] (0 : ℝ)) (𝓝 (ghostCurvature τ ρ η γ zbar)) := by
  let b := ghostCurvature τ ρ η γ zbar
  let curvature := RtauCurvatureMagnitude τ ρ η γ
  have hb : 0 < b := hghost.curvature_pos
  have hzbar : 0 < zbar := lt_trans hghost.m₀_pos hghost.m₀_lt_zbar
  have hzbar1 : zbar < 1 :=
    lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one
  have hcurv : deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) zbar = -2 * b := by
    dsimp [b, ghostCurvature]
    ring
  have hcenter : curvature zbar = 2 * b := by
    change |deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) zbar| = 2 * b
    rw [hcurv, abs_of_nonpos]
    · ring
    · linarith
  have hcontinuous :=
    RtauCurvatureMagnitude_continuousAt τ ρ η γ zbar hρ hη hzbar hzbar1
  have hdomain : 0 < min zbar (1 - zbar) := by
    apply lt_min
    · exact hzbar
    · linarith
  have hnear : ∀ ε > 0, ∃ δ > 0, ∀ r, 0 < r → r < δ →
      |RtauBminus τ ρ η γ zbar r - b| < ε ∧
      |RtauBplus τ ρ η γ zbar r - b| < ε := by
    intro ε hε
    have hclose : ∀ᶠ u in 𝓝 zbar, dist (curvature u) (curvature zbar) < ε :=
      hcontinuous.tendsto.eventually (Metric.ball_mem_nhds _ hε)
    obtain ⟨δc, hδc, hball⟩ := Metric.eventually_nhds_iff.mp hclose
    let δ := min δc (min zbar (1 - zbar))
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    refine ⟨δ, hδ, ?_⟩
    intro r hr hrδ
    have hrδc : r < δc := lt_of_lt_of_le hrδ (min_le_left _ _)
    have hrdom : r < min zbar (1 - zbar) :=
      lt_of_lt_of_le hrδ (min_le_right _ _)
    have hwindow : Icc (zbar - r) (zbar + r) ⊆ Ioo 0 1 := by
      intro u hu
      constructor
      · rcases hu with ⟨hu₁, hu₂⟩
        have hrz : r < zbar := lt_of_lt_of_le hrdom (min_le_left _ _)
        linarith
      · rcases hu with ⟨hu₁, hu₂⟩
        have hrz : r < 1 - zbar := lt_of_lt_of_le hrdom (min_le_right _ _)
        linarith
    have hvalues :
        (curvature '' Icc (zbar - r) (zbar + r)).Nonempty := by
      refine ⟨curvature zbar, ?_⟩
      exact ⟨zbar, ⟨by linarith, by linarith⟩, rfl⟩
    have hbelow :
        BddBelow (curvature '' Icc (zbar - r) (zbar + r)) := by
      refine ⟨0, ?_⟩
      rintro x ⟨u, hu, rfl⟩
      exact abs_nonneg _
    have hcontinuousOn := RtauCurvatureMagnitude_continuousOn
      τ ρ η γ (zbar - r) (zbar + r) hρ hη hwindow
    have habove :
        BddAbove (curvature '' Icc (zbar - r) (zbar + r)) :=
      isCompact_Icc.bddAbove_image hcontinuousOn
    have hpointwise :
        ∀ u ∈ Icc (zbar - r) (zbar + r),
          2 * b - ε ≤ curvature u ∧ curvature u ≤ 2 * b + ε := by
      intro u hu
      rcases hu with ⟨hu₁, hu₂⟩
      have huabs : |u - zbar| ≤ r := by
        rw [abs_le]
        constructor <;> linarith
      have huBall : dist u zbar < δc := by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt huabs hrδc
      have hdist := hball (Metric.mem_ball.mpr huBall)
      rw [Real.dist_eq, hcenter] at hdist
      have habs := abs_lt.mp hdist
      exact ⟨by linarith, by linarith⟩
    have hminLower :
        2 * b - ε ≤
          sInf (curvature '' Icc (zbar - r) (zbar + r)) :=
      le_csInf hvalues (by
        rintro x ⟨u, hu, rfl⟩
        exact (hpointwise u hu).1)
    have hcentermem :
        curvature zbar ∈ curvature '' Icc (zbar - r) (zbar + r) :=
      ⟨zbar, ⟨by linarith, by linarith⟩, rfl⟩
    have hminUpper :
        sInf (curvature '' Icc (zbar - r) (zbar + r)) ≤ 2 * b := by
      rw [← hcenter]
      exact csInf_le hbelow hcentermem
    have hmaxLower :
        2 * b ≤ sSup (curvature '' Icc (zbar - r) (zbar + r)) := by
      rw [← hcenter]
      exact le_csSup habove hcentermem
    have hmaxUpper :
        sSup (curvature '' Icc (zbar - r) (zbar + r)) ≤ 2 * b + ε :=
      csSup_le hvalues (by
        rintro x ⟨u, hu, rfl⟩
        exact (hpointwise u hu).2)
    constructor
    · change |(1 / 2 : ℝ) *
        sInf (curvature '' Icc (zbar - r) (zbar + r)) - b| < ε
      rw [abs_lt]
      constructor <;> nlinarith
    · change |(1 / 2 : ℝ) *
        sSup (curvature '' Icc (zbar - r) (zbar + r)) - b| < ε
      rw [abs_lt]
      constructor <;> nlinarith
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      have hε : 0 < b - a := sub_pos.mpr ha
      obtain ⟨δ, hδ, hcoeff⟩ := hnear (b - a) hε
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      have h := (hcoeff r hr.1 hr.2).1
      have hlt : a < RtauBminus τ ρ η γ zbar r := by
        have habs := abs_lt.mp h
        linarith
      exact hlt
    · intro a ha
      have hε : 0 < a - b := sub_pos.mpr ha
      obtain ⟨δ, hδ, hcoeff⟩ := hnear (a - b) hε
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      have h := (hcoeff r hr.1 hr.2).1
      have hlt : RtauBminus τ ρ η γ zbar r < a := by
        have habs := abs_lt.mp h
        linarith
      exact hlt
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      have hε : 0 < b - a := sub_pos.mpr ha
      obtain ⟨δ, hδ, hcoeff⟩ := hnear (b - a) hε
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      have h := (hcoeff r hr.1 hr.2).2
      have hlt : a < RtauBplus τ ρ η γ zbar r := by
        have habs := abs_lt.mp h
        linarith
      exact hlt
    · intro a ha
      have hε : 0 < a - b := sub_pos.mpr ha
      obtain ⟨δ, hδ, hcoeff⟩ := hnear (a - b) hε
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      have h := (hcoeff r hr.1 hr.2).2
      have hlt : RtauBplus τ ρ η γ zbar r < a := by
        have habs := abs_lt.mp h
        linarith
      exact hlt

/-- Passage-time comparison from a differential inequality. If `F` is a
potential whose derivative along a trajectory is at most one, then its
increase between the endpoints cannot exceed elapsed time. -/
theorem passage_time_from_potential
    (q q' F F' : ℝ → ℝ) (t₀ t₁ x₀ x₁ : ℝ)
    (ht : t₀ < t₁)
    (hqcont : ContinuousOn q (Icc t₀ t₁))
    (hqder : ∀ t ∈ Ioo t₀ t₁, HasDerivAt q (q' t) t)
    (hFder : ∀ x, HasDerivAt F (F' x) x)
    (hprod : ∀ t ∈ Ioo t₀ t₁, F' (q t) * q' t ≤ 1)
    (hstart : q t₀ = x₀) (hend : q t₁ = x₁) :
    F x₁ - F x₀ ≤ t₁ - t₀ := by
  let H : ℝ → ℝ := fun t => F (q t) - t
  have hFcont : Continuous F :=
    continuous_iff_continuousAt.mpr fun x => (hFder x).continuousAt
  have hHcont : ContinuousOn H (Icc t₀ t₁) := by
    dsimp [H]
    exact (hFcont.comp_continuousOn hqcont).sub continuousOn_id
  have hHdiff : DifferentiableOn ℝ H (interior (Icc t₀ t₁)) := by
    intro t ht
    have ht' : t ∈ Ioo t₀ t₁ := by simpa [interior_Icc] using ht
    have hcomp := (hFder (q t)).comp t (hqder t ht')
    have hsub := hcomp.sub (hasDerivAt_id t)
    exact hsub.differentiableAt.differentiableWithinAt
  have hHder : ∀ t ∈ interior (Icc t₀ t₁), deriv H t ≤ 0 := by
    intro t ht
    have ht' : t ∈ Ioo t₀ t₁ := by simpa [interior_Icc] using ht
    have hcomp := (hFder (q t)).comp t (hqder t ht')
    have hsub := hcomp.sub (hasDerivAt_id t)
    have hEq : deriv H t = F' (q t) * q' t - 1 := by
      have hfun : H = (fun t => F (q t)) - id := by
        funext u
        simp [H]
      rw [hfun]
      exact hsub.deriv
    rw [hEq]
    linarith [hprod t ht']
  have hAnti : AntitoneOn H (Icc t₀ t₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hHcont hHdiff hHder
  have hEndpoints := hAnti ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
  simp [H, hstart, hend] at hEndpoints
  linarith

/-- Values of the payoff block at the four corners; these are not derivative
identities and are not, by themselves, Lemma 5.2. -/
theorem Q1_corner_values (ρ η : ℝ) :
    Q1 ρ η 0 0 = (1) ∧
    Q1 ρ η 0 1 = η ∧
    Q1 ρ η 1 0 = η ∧
    Q1 ρ η 1 1 = ρ := by
  constructor
  · norm_num [Q1]
  constructor
  · norm_num [Q1]
  constructor
  · norm_num [Q1]
  · norm_num [Q1]

/-- Elementary algebra for the diagonal and anti-diagonal rates. -/
theorem block_rate_identities (A B : ℝ) :
    (A+B) = A+B ∧ (A-B) = A-B ∧
      B^2 - B^2 = 0 := by
  constructor
  · rfl
  constructor
  · rfl
  · ring

/-- The exact symmetric bottleneck integral, using Mathlib's arctangent
antiderivative. -/
theorem bottleneck_integral_scaled (c r : ℝ) (hc : c ≠ 0) :
    (∫ x in -r..r, (c ^ 2 + x ^ 2)⁻¹) =
      c⁻¹ * (2 * Real.arctan (r / c)) := by
  rw [integral_inv_sq_add_sq (a := -r) (b := r) hc]
  have hdiv : -r / c = -(r / c) := by ring
  rw [hdiv, Real.arctan_neg]
  ring

/-- As the rescaled window expands, the arctangent factor tends to its
limiting value. This is the arctangent limit used in the sharp constant. -/
theorem arctangent_window_limit (r : ℝ) (hr : 0 < r) :
    Filter.Tendsto (fun x : ℝ => 2 * Real.arctan (r * Real.sqrt x))
      atTop (𝓝 Real.pi) := by
  have harg : Filter.Tendsto (fun x : ℝ => r * Real.sqrt x) atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop hr
  have h₁ : Filter.Tendsto (fun x : ℝ => Real.arctan (r * Real.sqrt x))
      atTop (𝓝 (Real.pi / 2)) :=
    tendsto_nhds_of_tendsto_nhdsWithin
      (Real.tendsto_arctan_atTop.comp harg)
  have h₂ : Filter.Tendsto (fun x : ℝ => 2 * Real.arctan (r * Real.sqrt x))
      atTop (𝓝 (2 * (Real.pi / 2))) :=
    h₁.const_mul 2
  convert h₂ using 1 <;> ring_nf

/-- The sharp small-epsilon limit of the scaled bottleneck integral. The
coefficient `2 / sqrt b` is the one arising from the exact integral identity. -/
theorem scaled_bottleneck_limit (r b : ℝ) (hr : 0 < r) (hb : 0 < b) :
    Filter.Tendsto
      (fun eps : ℝ => (2 / Real.sqrt b) *
        Real.arctan (r * Real.sqrt (b / eps)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / Real.sqrt b)) := by
  have hinv : Filter.Tendsto (fun eps : ℝ => eps⁻¹)
      (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hratio : Filter.Tendsto (fun eps : ℝ => b * eps⁻¹)
      (𝓝[>] (0 : ℝ)) atTop := hinv.const_mul_atTop hb
  have hsqrt : Filter.Tendsto (fun eps : ℝ => Real.sqrt (b * eps⁻¹))
      (𝓝[>] (0 : ℝ)) atTop := Real.tendsto_sqrt_atTop.comp hratio
  have harg : Filter.Tendsto (fun eps : ℝ => r * Real.sqrt (b * eps⁻¹))
      (𝓝[>] (0 : ℝ)) atTop := hsqrt.const_mul_atTop hr
  have hatanWithin : Filter.Tendsto
      (fun eps : ℝ => Real.arctan (r * Real.sqrt (b * eps⁻¹)))
      (𝓝[>] (0 : ℝ)) (𝓝[<] (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.comp harg
  have hatan : Filter.Tendsto
      (fun eps : ℝ => Real.arctan (r * Real.sqrt (b * eps⁻¹)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) :=
    tendsto_nhds_of_tendsto_nhdsWithin hatanWithin
  have hscaled := hatan.const_mul (2 / Real.sqrt b)
  convert hscaled using 1 <;> field_simp

/-- Adding the fixed diagonal speed coefficient gives the exact local
constant appearing in the manuscript's diagonal bottleneck estimate. -/
theorem local_bottleneck_constant_limit (S A r b : ℝ)
    (hr : 0 < r) (hb : 0 < b) :
    Filter.Tendsto
      (fun eps : ℝ => (2 * Real.arctan (r * Real.sqrt (b / eps))) /
        (S * A * Real.sqrt b))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / (S * A * Real.sqrt b))) := by
  have h := (scaled_bottleneck_limit r b hr hb).div_const (S * A)
  convert h using 1 <;> field_simp [Real.sqrt_ne_zero'.mpr hb]
  <;> ring_nf

/-- The off-window speed lower bound and its exact `K₀(r)` from the
Theorem 10.3 proof (manuscript, pp. 63–64). -/
def outsideSpeed (S m₀ m₁ : ℝ) (d dmin : ℝ → ℝ) (r : ℝ) : ℝ :=
  S * m₀ * (1 - m₁) ^ 2 * min (d r) (dmin r)

noncomputable def K0Outside (S m₀ m₁ : ℝ) (d dmin : ℝ → ℝ) (r : ℝ) : ℝ :=
  (m₁ - m₀) / outsideSpeed S m₀ m₁ d dmin r

theorem outsideSpeed_pos (S m₀ m₁ : ℝ) (d dmin : ℝ → ℝ) (r : ℝ)
    (hS : 0 < S) (hm₀ : 0 < m₀) (hm₁ : m₁ < 1)
    (hd : 0 < d r) (hdmin : 0 < dmin r) :
    0 < outsideSpeed S m₀ m₁ d dmin r := by
  unfold outsideSpeed
  positivity

theorem K0Outside_nonneg (S m₀ m₁ : ℝ) (d dmin : ℝ → ℝ) (r : ℝ)
    (hS : 0 < S) (hm₀ : 0 < m₀) (hm₁ : m₀ ≤ m₁) (hm₁' : m₁ < 1)
    (hd : 0 < d r) (hdmin : 0 < dmin r) :
    0 ≤ K0Outside S m₀ m₁ d dmin r := by
  unfold K0Outside
  exact div_nonneg (sub_nonneg.mpr hm₁)
    (le_of_lt (outsideSpeed_pos S m₀ m₁ d dmin r hS hm₀ hm₁' hd hdmin))

theorem outside_time_le_K0 (S m₀ m₁ : ℝ) (d dmin : ℝ → ℝ)
    (r duration : ℝ)
    (hS : 0 < S) (hm₀ : 0 < m₀) (hm₁ : m₀ ≤ m₁) (hm₁' : m₁ < 1)
    (hd : 0 < d r) (hdmin : 0 < dmin r)
    (hmeasure : outsideSpeed S m₀ m₁ d dmin r * duration ≤ m₁ - m₀) :
    duration ≤ K0Outside S m₀ m₁ d dmin r := by
  rw [K0Outside, le_div_iff₀
    (outsideSpeed_pos S m₀ m₁ d dmin r hS hm₀ hm₁' hd hdmin)]
  nlinarith [hmeasure]

def simpleGhostCompactStateSet (m₀ m₁ : ℝ) : Set (ℝ × ℝ) :=
  (Icc m₀ m₁ ×ˢ Icc m₀ 1) ∩ {p | p.1 ≤ p.2}

def simpleGhostAmbientBox (m₀ m₁ : ℝ) : Set (ℝ × ℝ) :=
  Icc m₀ m₁ ×ˢ Icc m₀ 1

noncomputable def simpleGhostPairDiagonal (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 * p.2)

noncomputable def simpleGhostPairAsymmetry (m₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.log (max p.2 m₀) - Real.log (max p.1 m₀)) / 2

noncomputable def simpleGhostD0
    (τ ρ η γ zbar : ℝ) (z : ℝ) : ℝ :=
  Gamma ρ γ z * (Rtau τ ρ η γ zbar - Rtau τ ρ η γ z)

noncomputable def simpleGhostPairDelta
    (τ ρ η γ zbar : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * modelIncentive τ ρ η γ (Rtau τ ρ η γ zbar) p.1 p.2 -
    diagonalDirection τ ρ η γ (Rtau τ ρ η γ zbar)
      (simpleGhostPairDiagonal p)

def simpleGhostOffDiagonalSet
    (m₀ m₁ zbar r : ℝ) : Set (ℝ × ℝ) :=
  simpleGhostCompactStateSet m₀ m₁ ∩
    {p | r ≤ |simpleGhostPairDiagonal p - zbar|}

def simpleGhostSeparatedSet
    (m₀ m₁ r : ℝ) : Set (ℝ × ℝ) :=
  simpleGhostCompactStateSet m₀ m₁ ∩
    {p | r ≤ simpleGhostPairAsymmetry m₀ p}

/-- Manuscript `d(r)`: the minimum zero-perturbation diagonal speed on the
projection of the compact state set outside the diagonal bottleneck window. -/
noncomputable def simpleGhostD (τ ρ η γ m₀ m₁ zbar r : ℝ) : ℝ :=
  sInf (simpleGhostD0 τ ρ η γ zbar ∘ simpleGhostPairDiagonal ''
    simpleGhostOffDiagonalSet m₀ m₁ zbar r)

/-- Manuscript `Delta_min(r)`: the minimum actual model comparison on the
compact set whose asymmetry coordinate is at least `r`. -/
noncomputable def simpleGhostDeltaMin
    (τ ρ η γ m₀ m₁ zbar r : ℝ) : ℝ :=
  sInf (simpleGhostPairDelta τ ρ η γ zbar ''
    simpleGhostSeparatedSet m₀ m₁ r)

/-- The exact outside-neighbourhood constant from Theorem 10.3. -/
noncomputable def simpleGhostK0
    (S τ ρ η γ m₀ m₁ zbar r : ℝ) : ℝ :=
  (m₁ - m₀) /
    (S * m₀ * (1 - m₁) ^ 2 *
      min (simpleGhostD τ ρ η γ m₀ m₁ zbar r)
        (simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r))

private theorem compact_positive_sInf_image
    {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) (hnonempty : K.Nonempty)
    {f : α → ℝ} (hcont : ContinuousOn f K)
    (hpos : ∀ x ∈ K, 0 < f x) :
    0 < sInf (f '' K) := by
  obtain ⟨c, hc, hbound⟩ :=
    hK.exists_forall_le' hcont hpos
  have hcinf : c ≤ sInf (f '' K) := by
    apply le_csInf (hnonempty.image f)
    rintro y ⟨x, hx, rfl⟩
    exact hbound x hx
  exact lt_of_lt_of_le hc hcinf

theorem simpleGhostCompactStateSet_isCompact (m₀ m₁ : ℝ) :
    IsCompact (simpleGhostCompactStateSet m₀ m₁) := by
  have hbox : IsCompact (simpleGhostAmbientBox m₀ m₁) :=
    isCompact_Icc.prod isCompact_Icc
  have hclosed : IsClosed (simpleGhostCompactStateSet m₀ m₁) := by
    change IsClosed ((Icc m₀ m₁ ×ˢ Icc m₀ 1) ∩ {p : ℝ × ℝ | p.1 ≤ p.2})
    exact (isClosed_Icc.prod isClosed_Icc).inter
      (isClosed_le continuous_fst continuous_snd)
  exact hbox.of_isClosed_subset hclosed (by
    change ((Icc m₀ m₁ ×ˢ Icc m₀ 1) ∩ {p : ℝ × ℝ | p.1 ≤ p.2}) ⊆
      Icc m₀ m₁ ×ˢ Icc m₀ 1
    exact inter_subset_left)

theorem simpleGhostPairDiagonal_continuous :
    Continuous (simpleGhostPairDiagonal) := by
  unfold simpleGhostPairDiagonal
  fun_prop

theorem simpleGhostPairAsymmetry_continuous (m₀ : ℝ) (hm₀ : 0 < m₀) :
    Continuous (simpleGhostPairAsymmetry m₀) := by
  unfold simpleGhostPairAsymmetry
  have hfst : Continuous (fun p : ℝ × ℝ => max p.1 m₀) :=
    continuous_fst.max continuous_const
  have hsnd : Continuous (fun p : ℝ × ℝ => max p.2 m₀) :=
    continuous_snd.max continuous_const
  have hfstlog : Continuous (fun p : ℝ × ℝ => Real.log (max p.1 m₀)) :=
    hfst.log fun p => ne_of_gt (lt_of_lt_of_le hm₀ (le_max_right _ _))
  have hsndlog : Continuous (fun p : ℝ × ℝ => Real.log (max p.2 m₀)) :=
    hsnd.log fun p => ne_of_gt (lt_of_lt_of_le hm₀ (le_max_right _ _))
  exact (hsndlog.sub hfstlog).div_const 2

theorem simpleGhostPairAsymmetry_eq_log_ratio
    (m₀ m₁ : ℝ) (p : ℝ × ℝ)
    (hm₀ : 0 < m₀)
    (hp : p ∈ simpleGhostCompactStateSet m₀ m₁) :
    simpleGhostPairAsymmetry m₀ p = Real.log (p.2 / p.1) / 2 := by
  have hpbox := hp.1
  have hm := hpbox.1
  have hM := hpbox.2
  have hmpos : 0 < p.1 := lt_of_lt_of_le hm₀ hm.1
  have hMpos : 0 < p.2 := lt_of_lt_of_le hm₀ hM.1
  have hmaxm : max p.1 m₀ = p.1 := max_eq_left hm.1
  have hmaxM : max p.2 m₀ = p.2 := max_eq_left hM.1
  rw [simpleGhostPairAsymmetry, hmaxM, hmaxm,
    ← Real.log_div hMpos.ne' hmpos.ne']

theorem simpleGhostPair_bounds
    (m₀ m₁ : ℝ) (p : ℝ × ℝ)
    (hp : p ∈ simpleGhostCompactStateSet m₀ m₁) :
    m₀ ≤ p.1 ∧ p.1 ≤ m₁ ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 := by
  have hpbox := hp.1
  exact ⟨hpbox.1.1, hpbox.1.2, hp.2, hpbox.2.2⟩

private theorem simpleGhostPair_bounds_from_box
    (m₀ m₁ : ℝ) (p : ℝ × ℝ)
    (hp : p ∈ simpleGhostAmbientBox m₀ m₁) :
    m₀ ≤ p.1 ∧ p.1 ≤ m₁ ∧ m₀ ≤ p.2 ∧ p.2 ≤ 1 := by
  exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩

theorem simpleGhostPairDiagonal_bounds
    (m₀ m₁ : ℝ) (hm₀ : 0 < m₀) (hm₁ : m₁ < 1)
    (p : ℝ × ℝ) (hp : p ∈ simpleGhostCompactStateSet m₀ m₁) :
    m₀ ≤ simpleGhostPairDiagonal p ∧
      simpleGhostPairDiagonal p < 1 := by
  have hb := simpleGhostPair_bounds m₀ m₁ p hp
  have hm0 : 0 ≤ p.1 := le_trans hm₀.le hb.1
  have hM0 : 0 ≤ p.2 := le_trans hm₀.le (le_trans hb.1 hb.2.2.1)
  have hmSq : p.1 ^ 2 ≤ p.1 * p.2 := by
    nlinarith [mul_le_mul_of_nonneg_left hb.2.2.1 hm0]
  have hzlo : p.1 ≤ Real.sqrt (p.1 * p.2) :=
    Real.le_sqrt_of_sq_le hmSq
  have hprod : p.1 * p.2 < 1 := by
    have hle : p.1 * p.2 ≤ p.1 :=
      (mul_le_mul_of_nonneg_left hb.2.2.2 hm0).trans_eq (mul_one _)
    exact lt_of_le_of_lt hle (lt_of_le_of_lt hb.2.1 hm₁)
  have hzhi : Real.sqrt (p.1 * p.2) < 1 := by
    apply (Real.sqrt_lt (mul_nonneg hm0 hM0) (by norm_num : 0 ≤ (1 : ℝ))).2
    simpa using hprod
  simpa [simpleGhostPairDiagonal] using
    (show m₀ ≤ Real.sqrt (p.1 * p.2) ∧ Real.sqrt (p.1 * p.2) < 1 from
      ⟨le_trans hb.1 hzlo, hzhi⟩)

private theorem simpleGhostPairDiagonal_bounds_on_box
    (m₀ m₁ : ℝ) (hm₀ : 0 < m₀) (hm₁ : m₁ < 1)
    (p : ℝ × ℝ) (hp : p ∈ simpleGhostAmbientBox m₀ m₁) :
    0 < simpleGhostPairDiagonal p ∧ simpleGhostPairDiagonal p < 1 := by
  have hp₁ := hp.1
  have hp₂ := hp.2
  have hx : 0 < p.1 := lt_of_lt_of_le hm₀ hp₁.1
  have hy : 0 < p.2 := lt_of_lt_of_le hm₀ hp₂.1
  have hprod : 0 < p.1 * p.2 := mul_pos hx hy
  have hprodlt : p.1 * p.2 < 1 := by
    have hle : p.1 * p.2 ≤ p.1 :=
      (mul_le_mul_of_nonneg_left hp₂.2 (le_of_lt hx)).trans_eq (mul_one _)
    exact lt_of_le_of_lt hle (lt_of_le_of_lt hp₁.2 hm₁)
  constructor
  · exact Real.sqrt_pos.2 hprod
  · apply (Real.sqrt_lt hprod.le (by norm_num : 0 ≤ (1 : ℝ))).2
    simpa using hprodlt

private theorem simpleGhostD0_continuousAt
    (τ ρ η γ zbar z : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hz : 0 < z) (hz1 : z < 1) :
    ContinuousAt (simpleGhostD0 τ ρ η γ zbar) z := by
  have hGamma : ContinuousAt (fun u : ℝ => Gamma ρ γ u) z := by
    unfold Gamma
    exact continuousAt_const.mul
      (continuousAt_id.rpow_const (Or.inl hz.ne'))
  have hR : ContinuousAt (fun u : ℝ => Rtau τ ρ η γ u) z :=
    (Rtau_contDiffAt τ ρ η γ z hρ hη hz hz1).continuousAt
  unfold simpleGhostD0
  exact hGamma.mul (continuousAt_const.sub hR)

private theorem simpleGhostPairDelta_continuousOn_box
    (τ ρ η γ m₀ m₁ zbar : ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hm₀ : 0 < m₀) (hm₁ : m₁ < 1) :
    ContinuousOn (simpleGhostPairDelta τ ρ η γ zbar)
      (simpleGhostAmbientBox m₀ m₁) := by
  let box := simpleGhostAmbientBox m₀ m₁
  have hxcont : ContinuousOn (fun p : ℝ × ℝ => p.1) box := by
    dsimp [box, simpleGhostAmbientBox]
    exact continuousOn_fst
  have hycont : ContinuousOn (fun p : ℝ × ℝ => p.2) box := by
    dsimp [box, simpleGhostAmbientBox]
    exact continuousOn_snd
  have hq1cont : ContinuousOn
      (fun p : ℝ × ℝ => Q1 ρ η p.1 p.2) box := by
    dsimp [box, simpleGhostAmbientBox]
    fun_prop [Q1]
  have hq2cont : ContinuousOn
      (fun p : ℝ × ℝ => Q2 ρ η p.1 p.2) box := by
    dsimp [box, simpleGhostAmbientBox]
    fun_prop [Q2]
  have hq3cont : ContinuousOn
      (fun p : ℝ × ℝ => Q3 ρ η p.1 p.2) box := by
    dsimp [box, simpleGhostAmbientBox]
    fun_prop [Q3]
  have hq1pos : ∀ p ∈ box, 0 < Q1 ρ η p.1 p.2 := by
    intro p hp
    have hb := simpleGhostPair_bounds_from_box m₀ m₁ p hp
    exact Q1_pos_y_le_one ρ η p.1 p.2 hρ hη
      (lt_of_lt_of_le hm₀ hb.1)
      (lt_of_le_of_lt hb.2.1 hm₁)
      (lt_of_lt_of_le hm₀ hb.2.2.1) hb.2.2.2
  have hq2pos : ∀ p ∈ box, 0 < Q2 ρ η p.1 p.2 := by
    intro p hp
    have hb := simpleGhostPair_bounds_from_box m₀ m₁ p hp
    exact Q2_pos_y_le_one ρ η p.1 p.2 hρ hη
      (lt_of_lt_of_le hm₀ hb.1)
      (lt_of_le_of_lt hb.2.1 hm₁)
      (lt_of_lt_of_le hm₀ hb.2.2.1) hb.2.2.2
  have hq3pos : ∀ p ∈ box, 0 < Q3 ρ η p.1 p.2 := by
    intro p hp
    have hb := simpleGhostPair_bounds_from_box m₀ m₁ p hp
    exact Q3_pos_y_le_one ρ η p.1 p.2 hρ
      (lt_of_lt_of_le hm₀ hb.1)
      (lt_of_le_of_lt hb.2.1 hm₁)
      (lt_of_lt_of_le hm₀ hb.2.2.1) hb.2.2.2
  have hq1pow : ContinuousOn
      (fun p : ℝ × ℝ => Real.rpow (Q1 ρ η p.1 p.2) (γ - 1)) box :=
    hq1cont.rpow_const (fun p hp => Or.inl (hq1pos p hp).ne')
  have hq2pow : ContinuousOn
      (fun p : ℝ × ℝ => Real.rpow (Q2 ρ η p.1 p.2) (γ - 1)) box :=
    hq2cont.rpow_const (fun p hp => Or.inl (hq2pos p hp).ne')
  have hq3pow : ContinuousOn
      (fun p : ℝ × ℝ => Real.rpow (Q3 ρ η p.1 p.2) (γ - 1)) box :=
    hq3cont.rpow_const (fun p hp => Or.inl (hq3pos p hp).ne')
  have hxycont : ContinuousOn (fun p : ℝ × ℝ => p.1 * p.2) box :=
    hxcont.mul hycont
  have hxypos : ∀ p ∈ box, 0 < p.1 * p.2 := by
    intro p hp
    have hb := simpleGhostPair_bounds_from_box m₀ m₁ p hp
    exact mul_pos (lt_of_lt_of_le hm₀ hb.1)
      (lt_of_lt_of_le hm₀ hb.2.2.1)
  have hxyPow : ContinuousOn
      (fun p : ℝ × ℝ => Real.rpow (p.1 * p.2) (γ - 1)) box :=
    hxycont.rpow_const (fun p hp => Or.inl (hxypos p hp).ne')
  have hslope : ContinuousOn
      (fun p : ℝ × ℝ => modelPayoffSlope τ ρ η γ p.1 p.2) box := by
    unfold modelPayoffSlope
    fun_prop [dQ1Own, dQ2Own, dQ3Own]
  have hmodel : ContinuousOn
      (fun p : ℝ × ℝ => modelIncentive τ ρ η γ
        (Rtau τ ρ η γ zbar) p.1 p.2) box := by
    unfold modelIncentive
    fun_prop
  have hleft : ContinuousOn
      (fun p : ℝ × ℝ => p.1 * modelIncentive τ ρ η γ
        (Rtau τ ρ η γ zbar) p.1 p.2) box :=
    hxcont.mul hmodel
  have hZcont : Continuous simpleGhostPairDiagonal :=
    simpleGhostPairDiagonal_continuous
  have hdiag : ContinuousOn
      (fun p : ℝ × ℝ => simpleGhostD0 τ ρ η γ zbar
        (simpleGhostPairDiagonal p)) box := by
    apply continuousOn_of_forall_continuousAt
    intro p hp
    have hz := simpleGhostPairDiagonal_bounds_on_box m₀ m₁ hm₀ hm₁ p hp
    have hD0 := simpleGhostD0_continuousAt τ ρ η γ zbar
      (simpleGhostPairDiagonal p) hρ hη hz.1 hz.2
    exact hD0.comp hZcont.continuousAt
  change ContinuousOn
    (fun p => p.1 * modelIncentive τ ρ η γ
      (Rtau τ ρ η γ zbar) p.1 p.2 -
      simpleGhostD0 τ ρ η γ zbar (simpleGhostPairDiagonal p)) box
  exact hleft.sub hdiag

theorem simpleGhostSeparatedSet_isCompact
    (m₀ m₁ r : ℝ) (hm₀ : 0 < m₀) :
    IsCompact (simpleGhostSeparatedSet m₀ m₁ r) := by
  have hKcompact := simpleGhostCompactStateSet_isCompact m₀ m₁
  have hclosed : IsClosed
      {p : ℝ × ℝ | r ≤ simpleGhostPairAsymmetry m₀ p} :=
    isClosed_le continuous_const
      (simpleGhostPairAsymmetry_continuous m₀ hm₀)
  unfold simpleGhostSeparatedSet
  exact hKcompact.inter_right hclosed

theorem simpleGhostSeparatedSet_nonempty
    (m₀ m₁ r : ℝ) (hm₀ : 0 < m₀)
    (hm₀m₁ : m₀ < m₁)
    (hm₁ : m₁ < 1)
    (hr : r ≤ Real.log (1 / m₀) / 2) :
    (simpleGhostSeparatedSet m₀ m₁ r).Nonempty := by
  have hp : (m₀, 1) ∈ simpleGhostCompactStateSet m₀ m₁ := by
    change ((m₀ ∈ Icc m₀ m₁ ∧ (1 : ℝ) ∈ Icc m₀ 1) ∧ m₀ ≤ 1)
    constructor
    · constructor
      · exact ⟨le_rfl, hm₀m₁.le⟩
      · exact ⟨(lt_trans hm₀m₁ hm₁).le, le_rfl⟩
    · exact (lt_trans hm₀m₁ hm₁).le
  have hasym :
      simpleGhostPairAsymmetry m₀ (m₀, 1) =
        Real.log (1 / m₀) / 2 := by
    rw [simpleGhostPairAsymmetry_eq_log_ratio m₀ m₁ (m₀, 1) hm₀ hp]
  refine ⟨(m₀, 1), ?_⟩
  change (m₀, 1) ∈ simpleGhostCompactStateSet m₀ m₁ ∧
    r ≤ simpleGhostPairAsymmetry m₀ (m₀, 1)
  exact ⟨hp, by rw [hasym]; exact hr⟩

theorem simpleGhostDeltaMin_pos
    (τ ρ η γ m₀ m₁ zbar r : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hr : 0 < r)
    (hrmax : r ≤ Real.log (1 / m₀) / 2) :
    0 < simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r := by
  let K := simpleGhostCompactStateSet m₀ m₁
  let Kr := simpleGhostSeparatedSet m₀ m₁ r
  let f := simpleGhostPairDelta τ ρ η γ zbar
  have hKcompact : IsCompact Kr :=
    simpleGhostSeparatedSet_isCompact m₀ m₁ r hghost.m₀_pos
  have hKnempty : Kr.Nonempty :=
    simpleGhostSeparatedSet_nonempty m₀ m₁ r hghost.m₀_pos
      (lt_trans hghost.m₀_lt_zbar hghost.zbar_lt_m₁)
      hghost.m₁_lt_one hrmax
  have hfcont : ContinuousOn f Kr := by
    apply (simpleGhostPairDelta_continuousOn_box τ ρ η γ m₀ m₁ zbar
      hρ hη hghost.m₀_pos hghost.m₁_lt_one).mono
    intro p hp
    change p ∈ simpleGhostSeparatedSet m₀ m₁ r at hp
    change p ∈ simpleGhostAmbientBox m₀ m₁
    exact hp.1.1
  have hfpos : ∀ p ∈ Kr, 0 < f p := by
    intro p hp
    change p ∈ simpleGhostCompactStateSet m₀ m₁ ∧
      r ≤ simpleGhostPairAsymmetry m₀ p at hp
    have hb := simpleGhostPair_bounds m₀ m₁ p hp.1
    have hxy : p.1 < p.2 := by
      by_contra hnot
      have hge : p.2 ≤ p.1 :=
        le_of_not_gt (show ¬ p.2 > p.1 by simpa [gt_iff_lt] using hnot)
      have heq : p.1 = p.2 := le_antisymm hb.2.2.1 hge
      have hasym := simpleGhostPairAsymmetry_eq_log_ratio
        m₀ m₁ p hghost.m₀_pos hp.1
      rw [heq] at hasym
      have hz : simpleGhostPairAsymmetry m₀ p = 0 := by
        rw [hasym]
        simp [div_self (ne_of_gt (lt_of_lt_of_le hghost.m₀_pos hb.1))]
      linarith
    have hcmp := modelComparisonDelta_ge_integral τ ρ η γ
      (Rtau τ ρ η γ zbar) p.1 p.2
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1
      (lt_of_lt_of_le hghost.m₀_pos hb.1) hxy hb.2.2.2
    have hDelta :
        simpleGhostPairDelta τ ρ η γ zbar p =
          p.1 * modelIncentive τ ρ η γ
            (Rtau τ ρ η γ zbar) p.1 p.2 -
            diagonalDirection τ ρ η γ (Rtau τ ρ η γ zbar)
              (Real.sqrt (p.1 * p.2)) := by
      rfl
    change 0 < simpleGhostPairDelta τ ρ η γ zbar p
    rw [hDelta]
    exact lt_of_lt_of_le hcmp.2 hcmp.1
  unfold simpleGhostDeltaMin
  exact compact_positive_sInf_image hKcompact hKnempty hfcont hfpos

theorem simpleGhostK0_eq_K0Outside
    (S τ ρ η γ m₀ m₁ zbar r : ℝ) :
    simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r =
      K0Outside S m₀ m₁
        (fun _ => simpleGhostD τ ρ η γ m₀ m₁ zbar r)
        (fun _ => simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r) r := by
  simp [simpleGhostK0, K0Outside, outsideSpeed]

theorem simpleGhostD_pos
    (τ ρ η γ m₀ m₁ zbar r : ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hr : 0 < r) (hrleft : r < zbar - m₀) :
    0 < simpleGhostD τ ρ η γ m₀ m₁ zbar r := by
  let K := simpleGhostCompactStateSet m₀ m₁
  let Kr := simpleGhostOffDiagonalSet m₀ m₁ zbar r
  let f := fun p : ℝ × ℝ =>
    simpleGhostD0 τ ρ η γ zbar (simpleGhostPairDiagonal p)
  have hKcompact : IsCompact K := simpleGhostCompactStateSet_isCompact m₀ m₁
  have hZcont : Continuous simpleGhostPairDiagonal :=
    simpleGhostPairDiagonal_continuous
  have hRadiusClosed : IsClosed
      {p : ℝ × ℝ | r ≤ |simpleGhostPairDiagonal p - zbar|} :=
    isClosed_le continuous_const
      (continuous_abs.comp (hZcont.sub continuous_const))
  have hKrcompact : IsCompact Kr := by
    dsimp [Kr, simpleGhostOffDiagonalSet, K]
    exact hKcompact.inter_right hRadiusClosed
  have hpair : (m₀, m₀) ∈ K := by
    change (m₀ ∈ Icc m₀ m₁ ∧ m₀ ∈ Icc m₀ 1) ∧ m₀ ≤ m₀
    constructor
    · constructor <;> simp only [mem_Icc]
      · exact ⟨le_rfl, (lt_trans hghost.m₀_lt_zbar hghost.zbar_lt_m₁).le⟩
      · exact ⟨le_rfl, (lt_trans hghost.m₀_lt_zbar
          (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)).le⟩
    · exact le_rfl
  have hZ00 : simpleGhostPairDiagonal (m₀, m₀) = m₀ := by
    simp [simpleGhostPairDiagonal, Real.sqrt_mul_self hghost.m₀_pos.le]
  have hpairRadius : r ≤ |simpleGhostPairDiagonal (m₀, m₀) - zbar| := by
    rw [hZ00, abs_of_neg (sub_neg.mpr hghost.m₀_lt_zbar)]
    linarith
  have hKrnonempty : Kr.Nonempty :=
    ⟨(m₀, m₀), ⟨hpair, hpairRadius⟩⟩
  have hfcont : ContinuousOn f Kr := by
    apply continuousOn_of_forall_continuousAt
    intro p hp
    have hb := simpleGhostPairDiagonal_bounds m₀ m₁
      hghost.m₀_pos hghost.m₁_lt_one p hp.1
    have hfa := simpleGhostD0_continuousAt τ ρ η γ zbar
      (simpleGhostPairDiagonal p) hρ hη
      (lt_of_lt_of_le hghost.m₀_pos hb.1) hb.2
    exact hfa.comp hZcont.continuousAt
  have hfpos : ∀ p ∈ Kr, 0 < f p := by
    intro p hp
    have hb := simpleGhostPairDiagonal_bounds m₀ m₁
      hghost.m₀_pos hghost.m₁_lt_one p hp.1
    have hneq : simpleGhostPairDiagonal p ≠ zbar := by
      intro heq
      change p ∈ K ∧ r ≤ |simpleGhostPairDiagonal p - zbar| at hp
      rw [heq] at hp
      simp at hp
      linarith
    have hgap := hghost.strict_max (simpleGhostPairDiagonal p)
      hb.1 hb.2.le hneq
    have hGamma : 0 < Gamma ρ γ (simpleGhostPairDiagonal p) := by
      unfold Gamma
      exact mul_pos (mul_pos hγ (Real.rpow_pos_of_pos hρ γ))
        (Real.rpow_pos_of_pos (lt_of_lt_of_le hghost.m₀_pos hb.1) _)
    unfold f simpleGhostD0
    exact mul_pos hGamma (sub_pos.mpr hgap)
  unfold simpleGhostD
  exact compact_positive_sInf_image hKrcompact hKrnonempty hfcont hfpos

theorem simpleGhostD_lower_bound
    (τ ρ η γ m₀ m₁ zbar r : ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hr : 0 < r) (hrleft : r < zbar - m₀)
    (p : ℝ × ℝ) (hp : p ∈ simpleGhostOffDiagonalSet m₀ m₁ zbar r) :
    simpleGhostD τ ρ η γ m₀ m₁ zbar r ≤
      simpleGhostD0 τ ρ η γ zbar (simpleGhostPairDiagonal p) := by
  unfold simpleGhostD
  have hbdd :
      BddBelow
        ((simpleGhostD0 τ ρ η γ zbar ∘ simpleGhostPairDiagonal) ''
          simpleGhostOffDiagonalSet m₀ m₁ zbar r) := by
    refine ⟨0, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    have hb := simpleGhostPairDiagonal_bounds m₀ m₁
      hghost.m₀_pos hghost.m₁_lt_one q hq.1
    have hneq : simpleGhostPairDiagonal q ≠ zbar := by
      intro heq
      change q ∈ simpleGhostCompactStateSet m₀ m₁ ∧
        r ≤ |simpleGhostPairDiagonal q - zbar| at hq
      rw [heq] at hq
      simp at hq
      linarith
    have hgap := hghost.strict_max (simpleGhostPairDiagonal q)
      hb.1 hb.2.le hneq
    have hGamma : 0 < Gamma ρ γ (simpleGhostPairDiagonal q) := by
      unfold Gamma
      exact mul_pos (mul_pos hγ (Real.rpow_pos_of_pos hρ γ))
        (Real.rpow_pos_of_pos (lt_of_lt_of_le hghost.m₀_pos hb.1) _)
    unfold simpleGhostD0
    exact mul_nonneg hGamma.le (sub_nonneg.mpr hgap.le)
  have hmem :
      simpleGhostD0 τ ρ η γ zbar (simpleGhostPairDiagonal p) ∈
        (simpleGhostD0 τ ρ η γ zbar ∘ simpleGhostPairDiagonal) ''
          simpleGhostOffDiagonalSet m₀ m₁ zbar r :=
    ⟨p, hp, rfl⟩
  exact csInf_le hbdd hmem

theorem simpleGhostK0_pos
    (S τ ρ η γ m₀ m₁ zbar r : ℝ)
    (hS : 0 < S)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hr : 0 < r) (hrleft : r < zbar - m₀)
    (hrmax : r ≤ Real.log (1 / m₀) / 2) :
    0 < simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r := by
  have hd := simpleGhostD_pos τ ρ η γ m₀ m₁ zbar
    r hρ hη hγ hghost hr hrleft
  have hdelta := simpleGhostDeltaMin_pos τ ρ η γ m₀ m₁ zbar r
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost hr hrmax
  have hden :
      0 < S * m₀ * (1 - m₁) ^ 2 *
        min (simpleGhostD τ ρ η γ m₀ m₁ zbar r)
          (simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r) := by
    have h1m : 0 < 1 - m₁ := by linarith [hghost.m₁_lt_one]
    have hsquare : 0 < (1 - m₁) ^ 2 := sq_pos_of_pos h1m
    have hfactor : 0 < S * m₀ * (1 - m₁) ^ 2 :=
      mul_pos (mul_pos hS hghost.m₀_pos) hsquare
    exact mul_pos hfactor (lt_min hd hdelta)
  unfold simpleGhostK0
  apply div_pos
  · linarith [hghost.m₀_lt_zbar, hghost.zbar_lt_m₁]
  · exact hden

/-! The following is only the elementary cone ratio inequality, not the
contraction-rate estimate of Lemma 10.6. -/
theorem cone_ratio_bound (theta delta s : ℝ)
    (hdelta : 0 < delta) (hcone : s ≤ theta * delta) :
    s / delta ≤ theta ∧ 0 < delta := by
  exact ⟨(div_le_iff₀ hdelta).2 hcone, hdelta⟩

/-- Translation of Theorem 9.13: all scalar hypotheses are retained explicitly.
This is an exact proposition, not an additional proof. -/
structure Theorem913Hyp (τ C η ρ γ : ℝ) : Prop where
  gamma : 0 < γ ∧ γ < 1
  tau : 0 < τ
  Cbounds : -τ < C ∧ C < 0
  eta : 0 < η ∧ η ≤ 1
  rho_eta : ρ * (1 + C) > (1 - τ) * η

/-! ### The actual diagonal scalar ODE -/

/-- The prefactor of the manuscript's actual diagonal ODE after
`D(z) = Gamma(z) (C - Rtau(z))` is substituted. -/
noncomputable def diagonalSpeedFactor (ρ γ z : ℝ) : ℝ :=
  z * (1 - z) ^ 2 * Gamma ρ γ z

/-- The exact diagonal vector field for `C = Rtau(zbar) + epsilon`, obtained
from equation (2.4) and the proved model-to-direction identity. -/
noncomputable def diagonalScalarField
    (S τ ρ η γ zbar eps z : ℝ) : ℝ :=
  S * z * (1 - z) ^ 2 *
    diagonalDirection τ ρ η γ (Rtau τ ρ η γ zbar + eps) z

/-- The manuscript's `A_r^+ = max_{|u-zbar|≤r} u(1-u)^2 Gamma(u)`,
represented by the supremum of the same compact-window image. -/
noncomputable def diagonalAplus
    (ρ γ zbar r : ℝ) : ℝ :=
  sSup (diagonalSpeedFactor ρ γ '' Icc (zbar - r) (zbar + r))

/-- On the manuscript's parameter range, the diagonal speed prefactor is
positive at every interior probability. -/
theorem diagonalSpeedFactor_pos
    (ρ γ z : ℝ) (hρ : 0 < ρ) (hγ : 0 < γ) (hz : 0 < z) (hz1 : z < 1) :
    0 < diagonalSpeedFactor ρ γ z := by
  have hρpow : 0 < Real.rpow ρ γ := Real.rpow_pos_of_pos hρ γ
  have hzpow : 0 < Real.rpow z (2 * γ) := Real.rpow_pos_of_pos hz (2 * γ)
  unfold diagonalSpeedFactor Gamma
  positivity

/-- The diagonal speed prefactor is bounded by one on the manuscript's
parameter range and probability domain. -/
theorem diagonalSpeedFactor_le_one
    (ρ γ z : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    diagonalSpeedFactor ρ γ z ≤ 1 := by
  have hρpow : Real.rpow ρ γ ≤ 1 :=
    Real.rpow_le_one hρ.le hρ1 hγ.le
  have hzpow : Real.rpow z (2 * γ) ≤ 1 :=
    Real.rpow_le_one hz hz1 (by positivity)
  have hweight : z * (1 - z) ^ 2 ≤ 1 := by
    have hsquare : (1 - z) ^ 2 ≤ 1 := by nlinarith [sq_nonneg z]
    calc
      z * (1 - z) ^ 2 ≤ 1 * 1 := by gcongr
      _ = 1 := by ring
  have hweight_nonneg : 0 ≤ z * (1 - z) ^ 2 := by positivity
  have hρpow_nonneg : 0 ≤ Real.rpow ρ γ :=
    (Real.rpow_pos_of_pos hρ γ).le
  have hzpow_nonneg : 0 ≤ Real.rpow z (2 * γ) :=
    Real.rpow_nonneg hz (2 * γ)
  calc
    diagonalSpeedFactor ρ γ z =
        (z * (1 - z) ^ 2) * γ * Real.rpow ρ γ *
          Real.rpow z (2 * γ) := by
            simp [diagonalSpeedFactor, Gamma]
            ring
    _ ≤ 1 * 1 * 1 * 1 := by
      gcongr
    _ = 1 := by ring

/-- The coefficient `A_r^+` is well-defined and bounds each value of the
actual diagonal speed prefactor on its radius-`r` window. -/
theorem diagonalAplus_bounds
    (ρ γ zbar r : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hwindow : Icc (zbar - r) (zbar + r) ⊆ Icc 0 1)
    (z : ℝ) (hz : z ∈ Icc (zbar - r) (zbar + r)) :
    diagonalSpeedFactor ρ γ z ≤ diagonalAplus ρ γ zbar r := by
  have habove :
      BddAbove (diagonalSpeedFactor ρ γ '' Icc (zbar - r) (zbar + r)) := by
    refine ⟨1, ?_⟩
    rintro x ⟨u, hu, rfl⟩
    exact diagonalSpeedFactor_le_one ρ γ u hρ hρ1 hγ hγ1
      (hwindow hu).1 (hwindow hu).2
  exact le_csSup habove ⟨z, hz, rfl⟩

/-- Continuity of the actual diagonal prefactor on the interior domain. -/
theorem diagonalSpeedFactor_continuousAt
    (ρ γ z : ℝ) (hz : z ≠ 0) :
    ContinuousAt (diagonalSpeedFactor ρ γ) z := by
  have hpow : ContinuousAt (fun u : ℝ => u ^ (2 * γ)) z :=
    continuousAt_id.rpow_const (Or.inl hz)
  have hGamma : ContinuousAt (fun u : ℝ => Gamma ρ γ u) z := by
    unfold Gamma
    change ContinuousAt (fun u : ℝ => (γ * ρ ^ γ) * u ^ (2 * γ)) z
    exact continuousAt_const.mul hpow
  have hweight : ContinuousAt (fun u : ℝ => (1 - u) ^ 2) z :=
    (continuousAt_const.sub continuousAt_id).pow 2
  exact (continuousAt_id.mul hweight).mul hGamma

/-- The exact manuscript coefficient `A_r^+` converges to the diagonal
prefactor as the radius shrinks. -/
theorem diagonalAplus_tendsto
    (ρ γ zbar : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hzbar : 0 < zbar) (hzbar1 : zbar < 1) :
    Tendsto (fun r => diagonalAplus ρ γ zbar r)
      (𝓝[>] (0 : ℝ)) (𝓝 (diagonalSpeedFactor ρ γ zbar)) := by
  have hcontinuous := diagonalSpeedFactor_continuousAt ρ γ zbar (ne_of_gt hzbar)
  have hdomain : 0 < min zbar (1 - zbar) := by
    apply lt_min
    · exact hzbar
    · linarith
  have hnear : ∀ ε > 0, ∃ δ > 0, ∀ r, 0 < r → r < δ →
      |diagonalAplus ρ γ zbar r - diagonalSpeedFactor ρ γ zbar| < ε := by
    intro ε hε
    have hεhalf : 0 < ε / 2 := by positivity
    have hclose : ∀ᶠ u in 𝓝 zbar,
        dist (diagonalSpeedFactor ρ γ u) (diagonalSpeedFactor ρ γ zbar) < ε / 2 :=
      hcontinuous.tendsto.eventually (Metric.ball_mem_nhds _ hεhalf)
    obtain ⟨δc, hδc, hball⟩ := Metric.eventually_nhds_iff.mp hclose
    let δ := min δc (min zbar (1 - zbar))
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    refine ⟨δ, hδ, ?_⟩
    intro r hr hrδ
    have hrδc : r < δc := lt_of_lt_of_le hrδ (min_le_left _ _)
    have hrdom : r < min zbar (1 - zbar) :=
      lt_of_lt_of_le hrδ (min_le_right _ _)
    have hwindow : Icc (zbar - r) (zbar + r) ⊆ Icc 0 1 := by
      intro u hu
      rcases hu with ⟨hu₁, hu₂⟩
      constructor
      · have hrz : r < zbar := lt_of_lt_of_le hrdom (min_le_left _ _)
        linarith
      · have hrz : r < 1 - zbar := lt_of_lt_of_le hrdom (min_le_right _ _)
        linarith
    have hvalues :
        (diagonalSpeedFactor ρ γ '' Icc (zbar - r) (zbar + r)).Nonempty := by
      refine ⟨diagonalSpeedFactor ρ γ zbar, ⟨zbar, ?_, rfl⟩⟩
      constructor <;> linarith
    have habove :
        BddAbove (diagonalSpeedFactor ρ γ '' Icc (zbar - r) (zbar + r)) := by
      refine ⟨1, ?_⟩
      rintro x ⟨u, hu, rfl⟩
      exact diagonalSpeedFactor_le_one ρ γ u hρ hρ1 hγ hγ1
        (hwindow hu).1 (hwindow hu).2
    have hpointwise :
        ∀ u ∈ Icc (zbar - r) (zbar + r),
          diagonalSpeedFactor ρ γ u ≤ diagonalSpeedFactor ρ γ zbar + ε / 2 := by
      intro u hu
      rcases hu with ⟨hu₁, hu₂⟩
      have huabs : |u - zbar| ≤ r := by
        rw [abs_le]
        constructor <;> linarith
      have huBall : dist u zbar < δc := by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt huabs hrδc
      have hdist := hball (Metric.mem_ball.mpr huBall)
      rw [Real.dist_eq] at hdist
      linarith [abs_lt.mp hdist]
    have hcenter :
        diagonalSpeedFactor ρ γ zbar ∈
          diagonalSpeedFactor ρ γ '' Icc (zbar - r) (zbar + r) := by
      refine ⟨zbar, ?_, rfl⟩
      constructor <;> linarith
    have hlow :
        diagonalSpeedFactor ρ γ zbar ≤ diagonalAplus ρ γ zbar r :=
      le_csSup habove hcenter
    have hhigh :
        diagonalAplus ρ γ zbar r ≤ diagonalSpeedFactor ρ γ zbar + ε / 2 :=
      csSup_le hvalues (by
        rintro x ⟨u, hu, rfl⟩
        exact hpointwise u hu)
    rw [abs_lt]
    constructor <;> nlinarith
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hε : 0 < diagonalSpeedFactor ρ γ zbar - a := sub_pos.mpr ha
    obtain ⟨δ, hδ, hcoeff⟩ := hnear
      (diagonalSpeedFactor ρ γ zbar - a) hε
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have habs := abs_lt.mp (hcoeff r hr.1 hr.2)
    have hlt : a < diagonalAplus ρ γ zbar r := by linarith
    exact hlt
  · intro a ha
    have hε : 0 < a - diagonalSpeedFactor ρ γ zbar := sub_pos.mpr ha
    obtain ⟨δ, hδ, hcoeff⟩ := hnear
      (a - diagonalSpeedFactor ρ γ zbar) hε
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have habs := abs_lt.mp (hcoeff r hr.1 hr.2)
    have hlt : diagonalAplus ρ γ zbar r < a := by linarith
    exact hlt

/-- The actual diagonal ODE is exactly equation (2.4), with the manuscript's
perturbation convention `C = Rtau(zbar) + epsilon`. -/
theorem diagonalScalarField_eq_model_ode
    (S τ ρ η γ zbar eps z : ℝ) (hρ : 0 < ρ) (hz : 0 < z) :
    diagonalScalarField S τ ρ η γ zbar eps z =
      S * z ^ 2 * (1 - z) ^ 2 *
        modelIncentive τ ρ η γ (Rtau τ ρ η γ zbar + eps) z z := by
  calc
    diagonalScalarField S τ ρ η γ zbar eps z =
        S * z * (1 - z) ^ 2 *
          (z * modelIncentive τ ρ η γ (Rtau τ ρ η γ zbar + eps) z z) := by
            unfold diagonalScalarField
            rw [modelIncentive_diagonal_direction τ ρ η γ
              (Rtau τ ρ η γ zbar + eps) z hρ hz]
    _ = S * z ^ 2 * (1 - z) ^ 2 *
          modelIncentive τ ρ η γ (Rtau τ ρ η γ zbar + eps) z z := by ring

/-- Substituting the diagonal identity and perturbation convention gives the
exact scalar field used in the bottleneck comparison. -/
theorem diagonalScalarField_eq_gap_form
    (S τ ρ η γ zbar eps z : ℝ) :
    diagonalScalarField S τ ρ η γ zbar eps z =
      S * diagonalSpeedFactor ρ γ z *
        (eps + Rtau τ ρ η γ zbar - Rtau τ ρ η γ z) := by
  change S * z * (1 - z) ^ 2 *
      diagonalDirection τ ρ η γ (Rtau τ ρ η γ zbar + eps) z = _
  rw [diagonalDirection_perturbation]
  unfold diagonalSpeedFactor diagonalDirection Gamma
  ring

/-- Under Assumption 10.2, the perturbed scalar vector field is strictly
positive throughout the passage interval `[m₀,m₁]`. -/
theorem diagonalScalarField_pos_on_simpleGhost_interval
    (S τ ρ η γ m₀ zbar m₁ eps z : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hγ : 0 < γ) (heps : 0 < eps)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hzlo : m₀ ≤ z) (hzhi : z ≤ m₁) :
    0 < diagonalScalarField S τ ρ η γ zbar eps z := by
  have hz : 0 < z := lt_of_lt_of_le hghost.m₀_pos hzlo
  have hz1 : z < 1 := lt_of_le_of_lt hzhi hghost.m₁_lt_one
  have hgap : 0 ≤ Rtau τ ρ η γ zbar - Rtau τ ρ η γ z := by
    by_cases hzeq : z = zbar
    · simp [hzeq]
    · exact le_of_lt (sub_pos.mpr (hghost.strict_max z hzlo (by linarith) hzeq))
  have hfactor := diagonalSpeedFactor_pos ρ γ z hρ hγ hz hz1
  have hbracket : 0 < eps + Rtau τ ρ η γ zbar - Rtau τ ρ η γ z := by
    linarith
  rw [diagonalScalarField_eq_gap_form]
  exact mul_pos (mul_pos hS hfactor) hbracket

/-- The actual diagonal vector field is continuously differentiable on the
interior probability domain. -/
theorem diagonalScalarField_contDiffAt
    (S τ ρ η γ zbar eps z : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hz : 0 < z) (hz1 : z < 1) :
    ContDiffAt ℝ 1 (fun u => diagonalScalarField S τ ρ η γ zbar eps u) z := by
  have hR₂ : ContDiffAt ℝ 2 (fun u : ℝ => Rtau τ ρ η γ u) z :=
    Rtau_contDiffAt τ ρ η γ z hρ hη hz hz1
  have hR : ContDiffAt ℝ 1 (fun u : ℝ => Rtau τ ρ η γ u) z :=
    hR₂.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hpow : ContDiffAt ℝ 1 (fun u : ℝ => Real.rpow u (2 * γ)) z :=
    Real.contDiffAt_rpow_const_of_ne (n := (1 : WithTop ℕ∞)) (ne_of_gt hz)
  have hGamma : ContDiffAt ℝ 1 (fun u : ℝ => Gamma ρ γ u) z := by
    unfold Gamma
    have hconst : ContDiffAt ℝ 1 (fun _ : ℝ => γ * Real.rpow ρ γ) z :=
      contDiffAt_const
    exact hconst.mul hpow
  have hid : ContDiffAt ℝ 1 (fun u : ℝ => u) z := contDiffAt_id
  have hone : ContDiffAt ℝ 1 (fun _ : ℝ => (1 : ℝ)) z := contDiffAt_const
  have hweight : ContDiffAt ℝ 1 (fun u : ℝ => (1 - u) ^ 2) z :=
    (hone.sub hid).pow 2
  have hprefactor : ContDiffAt ℝ 1
      (fun u : ℝ => S * u * (1 - u) ^ 2 * Gamma ρ γ u) z :=
    (contDiffAt_const.mul hid).mul hweight |>.mul hGamma
  have hgap : ContDiffAt ℝ 1
      (fun u : ℝ => eps + Rtau τ ρ η γ zbar - Rtau τ ρ η γ u) z :=
    (contDiffAt_const.add contDiffAt_const).sub hR
  have hfun :
      (fun u : ℝ => diagonalScalarField S τ ρ η γ zbar eps u) =
        fun u => S * u * (1 - u) ^ 2 * Gamma ρ γ u *
          (eps + Rtau τ ρ η γ zbar - Rtau τ ρ η γ u) := by
    funext u
    rw [diagonalScalarField_eq_gap_form]
    unfold diagonalSpeedFactor
    ring
  have hfield : ContDiffAt ℝ 1
      (fun u : ℝ => diagonalScalarField S τ ρ η γ zbar eps u) z := by
    rw [hfun]
    exact hprefactor.mul hgap
  exact hfield

/-- Local Lipschitz regularity of the actual scalar vector field follows
from its model-specific `C¹` regularity. -/
theorem diagonalScalarField_locally_lipschitz
    (S τ ρ η γ zbar eps z : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hz : 0 < z) (hz1 : z < 1) :
    ∃ K : NNReal, ∃ s ∈ 𝓝 z,
      LipschitzOnWith K (fun u => diagonalScalarField S τ ρ η γ zbar eps u) s := by
  have hfield := diagonalScalarField_contDiffAt
    S τ ρ η γ zbar eps z hρ hη hz hz1
  obtain ⟨K, s, hs, hl⟩ := hfield.exists_lipschitzOnWith
  exact ⟨K, s, hs, hl⟩

/-- Projection onto the manuscript's compact passage interval. -/
def diagonalStateClamp (m₀ m₁ z : ℝ) : ℝ :=
  max m₀ (min z m₁)

theorem diagonalStateClamp_mem
    (m₀ m₁ z : ℝ) (hm₀m₁ : m₀ ≤ m₁) :
    diagonalStateClamp m₀ m₁ z ∈ Icc m₀ m₁ := by
  constructor
  · exact le_max_left _ _
  · exact max_le hm₀m₁ (min_le_right _ _)

theorem diagonalStateClamp_eq_self
    (m₀ m₁ z : ℝ) (hz₀ : m₀ ≤ z) (hz₁ : z ≤ m₁) :
    diagonalStateClamp m₀ m₁ z = z := by
  unfold diagonalStateClamp
  rw [min_eq_left hz₁, max_eq_right hz₀]

/-- Globally continuous reciprocal speed, defined by extending the actual
field constantly past the compact passage interval. On `[m₀,m₁]` this is
exactly the reciprocal of the manuscript's vector field. -/
noncomputable def diagonalFlightKernel
    (S τ ρ η γ m₀ zbar m₁ eps z : ℝ) : ℝ :=
  (diagonalScalarField S τ ρ η γ zbar eps
    (diagonalStateClamp m₀ m₁ z))⁻¹

/-- Time of flight from `m₀` to a diagonal state `z`, using the actual
manuscript field rather than a quadratic surrogate. -/
noncomputable def diagonalFlightTime
    (S τ ρ η γ m₀ zbar m₁ eps z : ℝ) : ℝ :=
  ∫ u in m₀..z, diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps u

theorem diagonalFlightTime_at_start
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ) :
    diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps m₀ = 0 := by
  simp [diagonalFlightTime]

/-- The actual reciprocal speed is continuous on the full compact passage
interval. -/
theorem diagonalFlightKernel_continuous
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    Continuous (diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps) := by
  have hm₀m₁ : m₀ ≤ m₁ :=
    le_trans hghost.m₀_lt_zbar.le hghost.zbar_lt_m₁.le
  have hfieldCont : ContinuousOn
      (diagonalScalarField S τ ρ η γ zbar eps) (Icc m₀ m₁) := by
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le hghost.m₀_pos hz.1
    have hz1 : z < 1 := lt_of_le_of_lt hz.2 hghost.m₁_lt_one
    exact (diagonalScalarField_contDiffAt S τ ρ η γ zbar eps z
      hρ hη hz0 hz1).continuousAt.continuousWithinAt
  have hclampCont : Continuous (diagonalStateClamp m₀ m₁) := by
    unfold diagonalStateClamp
    exact continuous_const.max (continuous_id.min continuous_const)
  have hfieldComp : Continuous
      (fun z => diagonalScalarField S τ ρ η γ zbar eps
        (diagonalStateClamp m₀ m₁ z)) := by
    apply continuousOn_univ.mp
    apply hfieldCont.comp hclampCont.continuousOn
    intro z _
    exact diagonalStateClamp_mem m₀ m₁ z hm₀m₁
  have hfieldPos : ∀ z,
      0 < diagonalScalarField S τ ρ η γ zbar eps
        (diagonalStateClamp m₀ m₁ z) := by
    intro z
    have hc := diagonalStateClamp_mem m₀ m₁ z hm₀m₁
    exact diagonalScalarField_pos_on_simpleGhost_interval S τ ρ η γ
      m₀ zbar m₁ eps (diagonalStateClamp m₀ m₁ z)
      hS hρ hγ heps hghost hc.1 hc.2
  have hkernelCont : Continuous
      (fun z => (diagonalScalarField S τ ρ η γ zbar eps
        (diagonalStateClamp m₀ m₁ z))⁻¹) :=
    hfieldComp.inv₀ (fun z => (hfieldPos z).ne')
  change Continuous (fun z => (diagonalScalarField S τ ρ η γ zbar eps
    (diagonalStateClamp m₀ m₁ z))⁻¹)
  exact hkernelCont

/-- Positivity of the actual reciprocal speed on `[m₀,m₁]`. -/
theorem diagonalFlightKernel_pos
    (S τ ρ η γ m₀ zbar m₁ eps z : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hγ : 0 < γ) (heps : 0 < eps)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hzlo : m₀ ≤ z) (hzhi : z ≤ m₁) :
    0 < diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps z := by
  rw [diagonalFlightKernel, diagonalStateClamp_eq_self m₀ m₁ z hzlo hzhi]
  exact inv_pos.mpr (diagonalScalarField_pos_on_simpleGhost_interval
    S τ ρ η γ m₀ zbar m₁ eps z hS hρ hγ heps hghost hzlo hzhi)

/-- Interval integrability of reciprocal speed on the passage interval. -/
theorem diagonalFlightKernel_intervalIntegrable
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    IntervalIntegrable (diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps)
      MeasureTheory.volume m₀ m₁ := by
  have hcont := diagonalFlightKernel_continuous
    S τ ρ η γ m₀ zbar m₁ eps hS hρ hη hγ heps hghost
  exact hcont.intervalIntegrable (μ := MeasureTheory.volume) m₀ m₁

/-- The time of flight has derivative equal to the exact reciprocal speed at
every state in the compact passage interval. -/
theorem diagonalFlightTime_hasDerivAt
    (S τ ρ η γ m₀ zbar m₁ eps z : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hz : z ∈ Icc m₀ m₁) :
    HasDerivAt (diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps)
      (diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps z) z := by
  have hkernel := diagonalFlightKernel_continuous
    S τ ρ η γ m₀ zbar m₁ eps hS hρ hη hγ heps hghost
  have hint : IntervalIntegrable
      (diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps)
      MeasureTheory.volume m₀ z :=
    hkernel.intervalIntegrable (μ := MeasureTheory.volume) m₀ z
  have hder := intervalIntegral.integral_hasDerivAt_right hint
    hkernel.aestronglyMeasurable.stronglyMeasurableAtFilter hkernel.continuousAt
  change HasDerivAt
    (fun u => ∫ x in m₀..u,
      diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps x)
    (diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps z) z
  exact hder

/-- The actual reciprocal-speed flight-time function is continuous on its
closed state interval. -/
theorem diagonalFlightTime_continuousOn
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    ContinuousOn (diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps) (Icc m₀ m₁) := by
  apply continuousOn_of_forall_continuousAt
  intro z hz
  exact (diagonalFlightTime_hasDerivAt S τ ρ η γ m₀ zbar m₁ eps z
    hS hρ hη hγ heps hghost hz).continuousAt

/-- The reciprocal-speed integral is strictly increasing on `[m₀,m₁]`. -/
theorem diagonalFlightTime_strictMonoOn
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    StrictMonoOn (diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps) (Icc m₀ m₁) := by
  intro x hx y hy hxy
  have hkernel := diagonalFlightKernel_continuous
    S τ ρ η γ m₀ zbar m₁ eps hS hρ hη hγ heps hghost
  have hmx : IntervalIntegrable
      (diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps)
      MeasureTheory.volume m₀ x :=
    hkernel.intervalIntegrable (μ := MeasureTheory.volume) m₀ x
  have hxyInt : IntervalIntegrable
      (diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps)
      MeasureTheory.volume x y :=
    hkernel.intervalIntegrable (μ := MeasureTheory.volume) x y
  have hxyPos : 0 < ∫ u in x..y,
      diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps u :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hxyInt
      (fun u hu => diagonalFlightKernel_pos S τ ρ η γ m₀ zbar m₁ eps u
        hS hρ hγ heps hghost (le_trans hx.1 (le_of_lt hu.1))
        (le_trans (le_of_lt hu.2) hy.2)) hxy
  have hsum := intervalIntegral.integral_add_adjacent_intervals hmx hxyInt
  change (∫ u in m₀..x, diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps u) <
    (∫ u in m₀..y, diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps u)
  rw [← hsum]
  linarith

/-- The actual diagonal passage duration is the reciprocal-speed integral. -/
noncomputable def diagonalPassageDuration
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ) : ℝ :=
  diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps m₁

/-- Every state in the compact passage interval has a unique time-of-flight
coordinate between zero and the total duration. -/
theorem diagonalFlightTime_bounds
    (S τ ρ η γ m₀ zbar m₁ eps z : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hz : z ∈ Icc m₀ m₁) :
    0 ≤ diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps z ∧
      diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps z ≤
        diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps := by
  have hmono := diagonalFlightTime_strictMonoOn
    S τ ρ η γ m₀ zbar m₁ eps hS hρ hη hγ heps hghost
  have hstart := diagonalFlightTime_at_start S τ ρ η γ m₀ zbar m₁ eps
  have h01 : m₀ ≤ m₁ :=
    le_trans hghost.m₀_lt_zbar.le hghost.zbar_lt_m₁.le
  have hm₀ : m₀ ∈ Icc m₀ m₁ := ⟨le_rfl, h01⟩
  have hm₁ : m₁ ∈ Icc m₀ m₁ := ⟨h01, le_rfl⟩
  constructor
  · rw [← hstart]
    exact hmono.monotoneOn hm₀ hz hz.1
  · change diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps z ≤
      diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps m₁
    exact hmono.monotoneOn hz hm₁ hz.2

/-- The exact flight-time coordinate is an order isomorphism between the
state interval and its time interval. -/
noncomputable def diagonalFlightTimeOrderIso
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    {z : ℝ // z ∈ Icc m₀ m₁} ≃o
      {t : ℝ // t ∈ Icc 0 (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps)} := by
  let F := diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps
  let f : {z : ℝ // z ∈ Icc m₀ m₁} →
      {t : ℝ // t ∈ Icc 0 (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps)} :=
    fun z => ⟨F z, diagonalFlightTime_bounds S τ ρ η γ m₀ zbar m₁ eps z
      hS hρ hη hγ heps hghost z.property⟩
  have hmonoOn := diagonalFlightTime_strictMonoOn
    S τ ρ η γ m₀ zbar m₁ eps hS hρ hη hγ heps hghost
  have hmono : StrictMono f := by
    intro x y hxy
    change F x < F y
    exact hmonoOn x.property y.property hxy
  have hcont := diagonalFlightTime_continuousOn
    S τ ρ η γ m₀ zbar m₁ eps hS hρ hη hγ heps hghost
  have h01 : m₀ ≤ m₁ :=
    le_trans hghost.m₀_lt_zbar.le hghost.zbar_lt_m₁.le
  have himage := hcont.image_Icc_of_monotoneOn h01 hmonoOn.monotoneOn
  have hstart := diagonalFlightTime_at_start S τ ρ η γ m₀ zbar m₁ eps
  have hend :
      diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps m₁ =
        diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps := rfl
  rw [hstart, hend] at himage
  have hsurj : Function.Surjective f := by
    intro t
    have ht : (t : ℝ) ∈ F '' Icc m₀ m₁ := by
      rw [himage]
      exact t.property
    rcases ht with ⟨z, hz, hFz⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    apply Subtype.ext
    exact hFz
  exact StrictMono.orderIsoOfSurjective f hmono hsurj

/-- The inverse flight-time map is the actual diagonal trajectory, expressed
on its closed time interval. -/
noncomputable def diagonalTrajectoryOn
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (t : {t : ℝ // t ∈ Icc 0
      (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps)}) :
    {z : ℝ // z ∈ Icc m₀ m₁} :=
  (diagonalFlightTimeOrderIso S τ ρ η γ m₀ zbar m₁ eps
    hS hρ hη hγ heps hghost).symm t

theorem diagonalTrajectoryOn_flightTime
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (t : {t : ℝ // t ∈ Icc 0
      (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps)}) :
    diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps
      (diagonalTrajectoryOn S τ ρ η γ m₀ zbar m₁ eps
        hS hρ hη hγ heps hghost t) = t := by
  let e := diagonalFlightTimeOrderIso S τ ρ η γ m₀ zbar m₁ eps
    hS hρ hη hγ heps hghost
  have h := e.apply_symm_apply t
  change (e (e.symm t)).val = t.val
  exact congrArg Subtype.val h

/-- Strict positivity of the finite time required by the actual reciprocal
speed integral. -/
theorem diagonalPassageDuration_pos
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    0 < diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps := by
  unfold diagonalPassageDuration diagonalFlightTime
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (diagonalFlightKernel_intervalIntegrable S τ ρ η γ m₀ zbar m₁ eps
      hS hρ hη hγ heps hghost)
  · intro z hz
    exact diagonalFlightKernel_pos S τ ρ η γ m₀ zbar m₁ eps z
      hS hρ hγ heps hghost (le_of_lt hz.1) (le_of_lt hz.2)
  · exact lt_trans hghost.m₀_lt_zbar hghost.zbar_lt_m₁

/-- Clamp an arbitrary real time to the finite passage interval. -/
def diagonalTimeClamp (T t : ℝ) : ℝ :=
  max 0 (min t T)

theorem diagonalTimeClamp_mem
    (T t : ℝ) (hT : 0 ≤ T) :
    diagonalTimeClamp T t ∈ Icc 0 T := by
  constructor
  · exact le_max_left _ _
  · exact max_le hT (min_le_right _ _)

theorem diagonalTimeClamp_eq_self
    (T t : ℝ) (ht₀ : 0 ≤ t) (htT : t ≤ T) :
    diagonalTimeClamp T t = t := by
  unfold diagonalTimeClamp
  rw [min_eq_left htT, max_eq_right ht₀]

/-- A globally defined extension of the inverse time-of-flight trajectory.
On the passage interval it is precisely the inverse of the actual flight-time
coordinate. -/
noncomputable def diagonalTrajectory
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (t : ℝ) : ℝ :=
  diagonalTrajectoryOn S τ ρ η γ m₀ zbar m₁ eps
    hS hρ hη hγ heps hghost
    ⟨diagonalTimeClamp
      (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps) t,
      diagonalTimeClamp_mem
        (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps) t
        (diagonalPassageDuration_pos S τ ρ η γ m₀ zbar m₁ eps
          hS hρ hη hγ heps hghost).le⟩

theorem diagonalTrajectory_eq_on_passage
    (S τ ρ η γ m₀ zbar m₁ eps t : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (ht : t ∈ Icc 0
      (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps)) :
    diagonalTrajectory S τ ρ η γ m₀ zbar m₁ eps
      hS hρ hη hγ heps hghost t =
      diagonalTrajectoryOn S τ ρ η γ m₀ zbar m₁ eps
        hS hρ hη hγ heps hghost ⟨t, ht⟩ := by
  unfold diagonalTrajectory diagonalTrajectoryOn
  have hclamp := diagonalTimeClamp_eq_self
    (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps) t ht.1 ht.2
  have htime : (⟨diagonalTimeClamp
      (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps) t,
      diagonalTimeClamp_mem
        (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps) t
        (diagonalPassageDuration_pos S τ ρ η γ m₀ zbar m₁ eps
          hS hρ hη hγ heps hghost).le⟩ :
      {t : ℝ // t ∈ Icc 0
        (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps)}) =
      ⟨t, ht⟩ := by
    apply Subtype.ext
    exact hclamp
  exact congrArg (fun u => ((diagonalFlightTimeOrderIso
    S τ ρ η γ m₀ zbar m₁ eps hS hρ hη hγ heps hghost).symm u : ℝ)) htime

theorem diagonalTrajectory_continuous
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    Continuous (diagonalTrajectory S τ ρ η γ m₀ zbar m₁ eps
      hS hρ hη hγ heps hghost) := by
  let T := diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps
  have hT : 0 ≤ T :=
    (diagonalPassageDuration_pos S τ ρ η γ m₀ zbar m₁ eps
      hS hρ hη hγ heps hghost).le
  have hclamp : Continuous (diagonalTimeClamp T) := by
    unfold diagonalTimeClamp
    exact continuous_const.max (continuous_id.min continuous_const)
  let iso := diagonalFlightTimeOrderIso S τ ρ η γ m₀ zbar m₁ eps
    hS hρ hη hγ heps hghost
  have htime : Continuous
      (fun t : ℝ => (⟨diagonalTimeClamp T t,
        diagonalTimeClamp_mem T t hT⟩ :
          {t : ℝ // t ∈ Icc 0 T})) :=
    Continuous.subtype_mk hclamp (fun t => diagonalTimeClamp_mem T t hT)
  have hstate : Continuous
      (fun t : ℝ => iso.symm
        ⟨diagonalTimeClamp T t, diagonalTimeClamp_mem T t hT⟩) :=
    iso.symm.continuous.comp htime
  exact continuous_subtypeVal.comp hstate

theorem diagonalTrajectory_hasDerivAt
    (S τ ρ η γ m₀ zbar m₁ eps t : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (ht : t ∈ Ioo 0
      (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps)) :
    HasDerivAt
      (diagonalTrajectory S τ ρ η γ m₀ zbar m₁ eps
        hS hρ hη hγ heps hghost)
      (diagonalScalarField S τ ρ η γ zbar eps
        (diagonalTrajectory S τ ρ η γ m₀ zbar m₁ eps
          hS hρ hη hγ heps hghost t)) t := by
  let F := diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps
  let T := diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps
  have htIcc : t ∈ Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  let x := diagonalTrajectoryOn S τ ρ η γ m₀ zbar m₁ eps
    hS hρ hη hγ heps hghost ⟨t, htIcc⟩
  have hx : (x : ℝ) ∈ Icc m₀ m₁ := x.property
  have hqeq :
      diagonalTrajectory S τ ρ η γ m₀ zbar m₁ eps
        hS hρ hη hγ heps hghost t = x := by
    exact diagonalTrajectory_eq_on_passage S τ ρ η γ m₀ zbar m₁ eps t
      hS hρ hη hγ heps hghost htIcc
  have hFder : HasDerivAt F
      (diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps x) x :=
    diagonalFlightTime_hasDerivAt S τ ρ η γ m₀ zbar m₁ eps x
      hS hρ hη hγ heps hghost hx
  have hFderAt : HasDerivAt F
      (diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps x)
      (diagonalTrajectory S τ ρ η γ m₀ zbar m₁ eps
        hS hρ hη hγ heps hghost t) := by
    rw [hqeq]
    exact hFder
  have hkpos : 0 < diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps x :=
    diagonalFlightKernel_pos S τ ρ η γ m₀ zbar m₁ eps x
      hS hρ hγ heps hghost hx.1 hx.2
  have hqcont : ContinuousAt
      (diagonalTrajectory S τ ρ η γ m₀ zbar m₁ eps
        hS hρ hη hγ heps hghost) t :=
    (diagonalTrajectory_continuous
      S τ ρ η γ m₀ zbar m₁ eps hS hρ hη hγ heps hghost).continuousAt
  have hlocal : ∀ᶠ s in 𝓝 t,
      F (diagonalTrajectory S τ ρ η γ m₀ zbar m₁ eps
        hS hρ hη hγ heps hghost s) = s := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo ht] with s hs
    rw [diagonalTrajectory_eq_on_passage S τ ρ η γ m₀ zbar m₁ eps s
      hS hρ hη hγ heps hghost ⟨le_of_lt hs.1, le_of_lt hs.2⟩]
    exact diagonalTrajectoryOn_flightTime S τ ρ η γ m₀ zbar m₁ eps
      hS hρ hη hγ heps hghost ⟨s, ⟨le_of_lt hs.1, le_of_lt hs.2⟩⟩
  have hinv := hFderAt.of_local_left_inverse hqcont hkpos.ne' hlocal
  have hk :
      diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps x =
        (diagonalScalarField S τ ρ η γ zbar eps x)⁻¹ := by
    rw [diagonalFlightKernel, diagonalStateClamp_eq_self m₀ m₁ x hx.1 hx.2]
  rw [hqeq]
  simpa [hk] using hinv

theorem diagonalTrajectory_start
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    diagonalTrajectory S τ ρ η γ m₀ zbar m₁ eps
      hS hρ hη hγ heps hghost 0 = m₀ := by
  have hTpos := diagonalPassageDuration_pos S τ ρ η γ m₀ zbar m₁ eps
    hS hρ hη hγ heps hghost
  have ht : (0 : ℝ) ∈ Icc 0
      (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps) :=
    ⟨le_rfl, hTpos.le⟩
  rw [diagonalTrajectory_eq_on_passage S τ ρ η γ m₀ zbar m₁ eps 0
    hS hρ hη hγ heps hghost ht]
  let iso := diagonalFlightTimeOrderIso S τ ρ η γ m₀ zbar m₁ eps
    hS hρ hη hγ heps hghost
  have h01 : m₀ ≤ m₁ :=
    le_trans hghost.m₀_lt_zbar.le hghost.zbar_lt_m₁.le
  let z₀ : {z : ℝ // z ∈ Icc m₀ m₁} := ⟨m₀, ⟨le_rfl, h01⟩⟩
  have hmap : iso z₀ = ⟨0, ht⟩ := by
    apply Subtype.ext
    exact diagonalFlightTime_at_start S τ ρ η γ m₀ zbar m₁ eps
  have hinv : iso.symm ⟨0, ht⟩ = z₀ := by
    calc
      iso.symm ⟨0, ht⟩ = iso.symm (iso z₀) :=
        congrArg iso.symm hmap.symm
      _ = z₀ := iso.symm_apply_apply z₀
  exact congrArg Subtype.val hinv

theorem diagonalTrajectory_end
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    diagonalTrajectory S τ ρ η γ m₀ zbar m₁ eps
      hS hρ hη hγ heps hghost
      (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps) = m₁ := by
  have hTpos := diagonalPassageDuration_pos S τ ρ η γ m₀ zbar m₁ eps
    hS hρ hη hγ heps hghost
  have ht : diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps ∈ Icc 0
      (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps) :=
    ⟨hTpos.le, le_rfl⟩
  rw [diagonalTrajectory_eq_on_passage S τ ρ η γ m₀ zbar m₁ eps _
    hS hρ hη hγ heps hghost ht]
  let iso := diagonalFlightTimeOrderIso S τ ρ η γ m₀ zbar m₁ eps
    hS hρ hη hγ heps hghost
  have h01 : m₀ ≤ m₁ :=
    le_trans hghost.m₀_lt_zbar.le hghost.zbar_lt_m₁.le
  let z₁ : {z : ℝ // z ∈ Icc m₀ m₁} := ⟨m₁, ⟨h01, le_rfl⟩⟩
  have hmap : iso z₁ =
      ⟨diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps, ht⟩ := by
    apply Subtype.ext
    rfl
  have hinv : iso.symm
      ⟨diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps, ht⟩ = z₁ := by
    calc
      iso.symm ⟨diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps, ht⟩ =
          iso.symm (iso z₁) := congrArg iso.symm hmap.symm
      _ = z₁ := iso.symm_apply_apply z₁
  exact congrArg Subtype.val hinv

theorem diagonalTrajectory_crosses_every_level
    (S τ ρ η γ m₀ zbar m₁ eps z : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hz : z ∈ Icc m₀ m₁) :
    ∃ t ∈ Icc 0 (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps),
      diagonalTrajectory S τ ρ η γ m₀ zbar m₁ eps
        hS hρ hη hγ heps hghost t = z := by
  let iso := diagonalFlightTimeOrderIso S τ ρ η γ m₀ zbar m₁ eps
    hS hρ hη hγ heps hghost
  let z' : {z : ℝ // z ∈ Icc m₀ m₁} := ⟨z, hz⟩
  let t' : {t : ℝ // t ∈ Icc 0
      (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps)} :=
    ⟨diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps z,
      diagonalFlightTime_bounds S τ ρ η γ m₀ zbar m₁ eps z
        hS hρ hη hγ heps hghost hz⟩
  have hmap : iso z' = t' := by
    apply Subtype.ext
    rfl
  have hinv : iso.symm t' = z' := by
    calc
      iso.symm t' = iso.symm (iso z') := congrArg iso.symm hmap.symm
      _ = z' := iso.symm_apply_apply z'
  refine ⟨t', t'.property, ?_⟩
  rw [diagonalTrajectory_eq_on_passage S τ ρ η γ m₀ zbar m₁ eps t'.val
    hS hρ hη hγ heps hghost t'.property]
  exact congrArg Subtype.val hinv

/-- Any differentiable solution of the actual diagonal ODE that stays in the
passage interval and starts at `m₀` agrees with the inverse flight-time
trajectory throughout the passage interval. -/
theorem diagonalTrajectory_unique_on_passage
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hη : 0 ≤ η) (hγ : 0 < γ)
    (heps : 0 < eps) (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (y : ℝ → ℝ)
    (hycont : ContinuousOn y
      (Icc 0 (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps)))
    (hydiff : ∀ t ∈ Ioo 0
      (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps),
        HasDerivAt y
          (diagonalScalarField S τ ρ η γ zbar eps (y t)) t)
    (hystart : y 0 = m₀)
    (hyrange : ∀ t ∈ Icc 0
      (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps),
        y t ∈ Icc m₀ m₁) :
    ∀ t ∈ Icc 0 (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps),
      y t = diagonalTrajectory S τ ρ η γ m₀ zbar m₁ eps
        hS hρ hη hγ heps hghost t := by
  let F := diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps
  let T := diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps
  let g := fun t : ℝ => F (y t) - t
  have hFcont : ContinuousOn F (Icc m₀ m₁) :=
    diagonalFlightTime_continuousOn S τ ρ η γ m₀ zbar m₁ eps
      hS hρ hη hγ heps hghost
  have hFcomp : ContinuousOn (fun t : ℝ => F (y t)) (Icc 0 T) :=
    hFcont.comp hycont hyrange
  have hgcont : ContinuousOn g (Icc 0 T) := by
    dsimp [g]
    exact hFcomp.sub continuousOn_id
  have hFstart : F m₀ = 0 :=
    diagonalFlightTime_at_start S τ ρ η γ m₀ zbar m₁ eps
  have hgstart : g 0 = 0 := by
    dsimp [g]
    rw [hystart, hFstart]
    norm_num
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    rw [hystart, diagonalTrajectory_start S τ ρ η γ m₀ zbar m₁ eps
      hS hρ hη hγ heps hghost]
  · have h0t : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hcont : ContinuousOn g (Icc 0 t) :=
      hgcont.mono (Icc_subset_Icc le_rfl ht.2)
    have hdiff : DifferentiableOn ℝ g (Ioo 0 t) := by
      intro s hs
      have hsT : s ∈ Ioo 0 T :=
        ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      have hstate := hyrange s
        ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩
      have hFder := diagonalFlightTime_hasDerivAt
        S τ ρ η γ m₀ zbar m₁ eps (y s)
        hS hρ hη hγ heps hghost hstate
      have hyder := hydiff s hsT
      have hfieldpos := diagonalScalarField_pos_on_simpleGhost_interval
        S τ ρ η γ m₀ zbar m₁ eps (y s) hS hρ hγ heps hghost
        hstate.1 hstate.2
      have hkernel :
          diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps (y s) =
            (diagonalScalarField S τ ρ η γ zbar eps (y s))⁻¹ := by
        dsimp [diagonalFlightKernel]
        rw [diagonalStateClamp_eq_self m₀ m₁ (y s) hstate.1 hstate.2]
      have hcomp : HasDerivAt (fun u : ℝ => F (y u))
          (diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps (y s) *
            diagonalScalarField S τ ρ η γ zbar eps (y s)) s := by
        exact hFder.comp s hyder
      have hprod :
          diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps (y s) *
            diagonalScalarField S τ ρ η γ zbar eps (y s) = 1 := by
        rw [hkernel]
        exact inv_mul_cancel₀ hfieldpos.ne'
      have hcomp' : HasDerivAt (fun u : ℝ => F (y u)) 1 s := by
        convert hcomp using 1
        exact hprod.symm
      have hgder : HasDerivAt g 0 s := by
        change HasDerivAt ((fun u : ℝ => F (y u)) - id) 0 s
        simpa using hcomp'.sub (hasDerivAt_id s)
      exact hgder.differentiableAt.differentiableWithinAt
    have hderivZero : ∀ s ∈ Ioo 0 t, deriv g s = 0 := by
      intro s hs
      have hsT : s ∈ Ioo 0 T :=
        ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      have hstate := hyrange s
        ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩
      have hFder := diagonalFlightTime_hasDerivAt
        S τ ρ η γ m₀ zbar m₁ eps (y s)
        hS hρ hη hγ heps hghost hstate
      have hyder := hydiff s hsT
      have hfieldpos := diagonalScalarField_pos_on_simpleGhost_interval
        S τ ρ η γ m₀ zbar m₁ eps (y s) hS hρ hγ heps hghost
        hstate.1 hstate.2
      have hkernel :
          diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps (y s) =
            (diagonalScalarField S τ ρ η γ zbar eps (y s))⁻¹ := by
        dsimp [diagonalFlightKernel]
        rw [diagonalStateClamp_eq_self m₀ m₁ (y s) hstate.1 hstate.2]
      have hcomp : HasDerivAt (fun u : ℝ => F (y u))
          (diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps (y s) *
            diagonalScalarField S τ ρ η γ zbar eps (y s)) s := by
        exact hFder.comp s hyder
      have hprod :
          diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps (y s) *
            diagonalScalarField S τ ρ η γ zbar eps (y s) = 1 := by
        rw [hkernel]
        exact inv_mul_cancel₀ hfieldpos.ne'
      have hcomp' : HasDerivAt (fun u : ℝ => F (y u)) 1 s := by
        convert hcomp using 1
        exact hprod.symm
      have hgder : HasDerivAt g 0 s := by
        change HasDerivAt ((fun u : ℝ => F (y u)) - id) 0 s
        simpa using hcomp'.sub (hasDerivAt_id s)
      exact hgder.deriv
    obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope g h0t hcont hdiff
    rw [hderivZero s hs] at hslope
    have hquot : (g t - g 0) / (t - 0) = 0 := by linarith
    have hnum : g t - g 0 = 0 := by
      have hden : t - 0 ≠ 0 := by linarith
      field_simp [hden] at hquot
      linarith
    have hFg : F (y t) = t := by
      have hgt : g t = g 0 := sub_eq_zero.mp hnum
      rw [hgstart] at hgt
      dsimp [g] at hgt
      linarith
    let q := diagonalTrajectory S τ ρ η γ m₀ zbar m₁ eps
      hS hρ hη hγ heps hghost t
    have hqrange : q ∈ Icc m₀ m₁ := by
      change diagonalTrajectory S τ ρ η γ m₀ zbar m₁ eps
        hS hρ hη hγ heps hghost t ∈ Icc m₀ m₁
      rw [diagonalTrajectory_eq_on_passage S τ ρ η γ m₀ zbar m₁ eps t
        hS hρ hη hγ heps hghost ht]
      exact (diagonalTrajectoryOn S τ ρ η γ m₀ zbar m₁ eps
        hS hρ hη hγ heps hghost ⟨t, ht⟩).property
    have hFq : F q = t := by
      dsimp [q, F]
      rw [diagonalTrajectory_eq_on_passage S τ ρ η γ m₀ zbar m₁ eps t
        hS hρ hη hγ heps hghost ht]
      exact diagonalTrajectoryOn_flightTime S τ ρ η γ m₀ zbar m₁ eps
        hS hρ hη hγ heps hghost ⟨t, ht⟩
    have hyq : y t = q := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstrict := diagonalFlightTime_strictMonoOn
          S τ ρ η γ m₀ zbar m₁ eps hS hρ hη hγ heps hghost
          (hyrange t ht) hqrange hlt
        change F (y t) < F q at hstrict
        rw [hFg, hFq] at hstrict
        exact (lt_irrefl t) hstrict
      · have hstrict := diagonalFlightTime_strictMonoOn
          S τ ρ η γ m₀ zbar m₁ eps hS hρ hη hγ heps hghost
          hqrange (hyrange t ht) hgt
        change F q < F (y t) at hstrict
        rw [hFq, hFg] at hstrict
        exact (lt_irrefl t) hstrict
    simpa [q] using hyq

/-- The actual diagonal speed on the Taylor window is bounded above by the
manuscript's `S A_r^+ (epsilon + b_r^+ (z-zbar)^2)`. -/
theorem diagonalScalarField_le_bottleneck
    (S τ ρ η γ m₀ zbar m₁ eps r₀ r z : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (heps : 0 < eps) (hr₀ : 0 < r₀)
    (hm₀ : m₀ < zbar - 2 * r₀) (hm₁ : zbar + 2 * r₀ < m₁)
    (htaylor : ∀ r, 0 < r → r ≤ r₀ →
      ∀ z, zbar - r ≤ z → z ≤ zbar + r →
        RtauBminus τ ρ η γ zbar r * (z - zbar) ^ 2 ≤
            Rtau τ ρ η γ zbar - Rtau τ ρ η γ z ∧
          Rtau τ ρ η γ zbar - Rtau τ ρ η γ z ≤
            RtauBplus τ ρ η γ zbar r * (z - zbar) ^ 2)
    (hr : 0 < r) (hrle : r ≤ r₀)
    (hzlo : zbar - r ≤ z) (hzhi : z ≤ zbar + r) :
    diagonalScalarField S τ ρ η γ zbar eps z ≤
      S * diagonalAplus ρ γ zbar r *
        (eps + RtauBplus τ ρ η γ zbar r * (z - zbar) ^ 2) := by
  have hwindow : Icc (zbar - r) (zbar + r) ⊆ Icc 0 1 := by
    intro u hu
    rcases hu with ⟨hulo, huhi⟩
    constructor
    · have hleft := hm₀
      have hmpos := hghost.m₀_pos
      have hrle' : r ≤ r₀ := hrle
      have hlo : 0 < zbar - r := by nlinarith
      linarith [hulo]
    · have hright := hm₁
      have hmone := hghost.m₁_lt_one
      have hrle' : r ≤ r₀ := hrle
      have hhi : zbar + r < 1 := by nlinarith
      linarith [huhi]
  have hfactor := diagonalAplus_bounds ρ γ zbar r hρ hρ1 hγ hγ1
    hwindow z ⟨hzlo, hzhi⟩
  have hApos : 0 < diagonalAplus ρ γ zbar r := by
    have hzbar_mem : zbar ∈ Icc (zbar - r) (zbar + r) := by
      constructor <;> linarith
    have hcenter := diagonalAplus_bounds ρ γ zbar r hρ hρ1 hγ hγ1
      hwindow zbar hzbar_mem
    have hcenterpos := diagonalSpeedFactor_pos ρ γ zbar hρ hγ
      (by linarith [hghost.m₀_pos, hghost.m₀_lt_zbar])
      (by linarith [hghost.zbar_lt_m₁, hghost.m₁_lt_one])
    exact lt_of_lt_of_le hcenterpos hcenter
  have hgap := (htaylor r hr hrle z hzlo hzhi).2
  have hgap_nonneg : 0 ≤ Rtau τ ρ η γ zbar - Rtau τ ρ η γ z := by
    by_cases hzeq : z = zbar
    · simp [hzeq]
    · have hzrange := hwindow ⟨hzlo, hzhi⟩
      have hm₀z : m₀ ≤ z := by have := hm₀; have := hrle; linarith
      exact le_of_lt (sub_pos.mpr (hghost.strict_max z hm₀z hzrange.2 hzeq))
  have hbracket_nonneg :
      0 ≤ eps + (Rtau τ ρ η γ zbar - Rtau τ ρ η γ z) := by positivity
  have hcoef_nonneg : 0 ≤ S * diagonalAplus ρ γ zbar r :=
    mul_nonneg hS.le hApos.le
  have hfactor_scaled :
      S * diagonalSpeedFactor ρ γ z ≤ S * diagonalAplus ρ γ zbar r :=
    mul_le_mul_of_nonneg_left hfactor hS.le
  have hbracket_bound :
      eps + (Rtau τ ρ η γ zbar - Rtau τ ρ η γ z) ≤
        eps + RtauBplus τ ρ η γ zbar r * (z - zbar) ^ 2 := by
    linarith
  calc
    diagonalScalarField S τ ρ η γ zbar eps z =
        S * diagonalSpeedFactor ρ γ z *
          (eps + (Rtau τ ρ η γ zbar - Rtau τ ρ η γ z)) := by
            rw [diagonalScalarField_eq_gap_form]
            ring
    _ ≤ S * diagonalAplus ρ γ zbar r *
          (eps + RtauBplus τ ρ η γ zbar r * (z - zbar) ^ 2) := by
            rw [show S * diagonalSpeedFactor ρ γ z *
                (eps + (Rtau τ ρ η γ zbar - Rtau τ ρ η γ z)) =
                  (S * diagonalSpeedFactor ρ γ z) *
                    (eps + (Rtau τ ρ η γ zbar - Rtau τ ρ η γ z)) by ring]
            exact (mul_le_mul_of_nonneg_right hfactor_scaled hbracket_nonneg).trans
              (mul_le_mul_of_nonneg_left hbracket_bound hcoef_nonneg)

/-- The passage time of the actual inverse trajectory dominates the
manuscript's quadratic bottleneck integral on every admissible window. -/
theorem diagonalPassageDuration_ge_bottleneck_integral
    (S τ ρ η γ m₀ zbar m₁ eps r₀ r : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (heps : 0 < eps) (hr₀ : 0 < r₀)
    (hm₀ : m₀ < zbar - 2 * r₀) (hm₁ : zbar + 2 * r₀ < m₁)
    (htaylor : ∀ r, 0 < r → r ≤ r₀ →
      ∀ z, zbar - r ≤ z → z ≤ zbar + r →
        RtauBminus τ ρ η γ zbar r * (z - zbar) ^ 2 ≤
            Rtau τ ρ η γ zbar - Rtau τ ρ η γ z ∧
          Rtau τ ρ η γ zbar - Rtau τ ρ η γ z ≤
            RtauBplus τ ρ η γ zbar r * (z - zbar) ^ 2)
    (hr : 0 < r) (hrle : r ≤ r₀) :
    (∫ u in zbar - r..zbar + r,
      (S * diagonalAplus ρ γ zbar r *
        (eps + RtauBplus τ ρ η γ zbar r * (u - zbar) ^ 2))⁻¹) ≤
      diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps := by
  let a := zbar - r
  let b := zbar + r
  let B : ℝ → ℝ := fun u =>
    (S * diagonalAplus ρ γ zbar r *
      (eps + RtauBplus τ ρ η γ zbar r * (u - zbar) ^ 2))⁻¹
  let K : ℝ → ℝ := diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps
  have hm₀m₁ : m₀ ≤ m₁ :=
    le_trans hghost.m₀_lt_zbar.le hghost.zbar_lt_m₁.le
  have hwindow : Icc a b ⊆ Icc 0 1 := by
    intro u hu
    rcases hu with ⟨huLo, huHi⟩
    constructor
    · dsimp [a, b] at huLo
      nlinarith [hm₀, hghost.m₀_pos, hrle, hr₀, huLo]
    · dsimp [a, b] at huHi
      nlinarith [hm₁, hghost.m₁_lt_one, hrle, hr₀, huHi]
  have hwindowOpen : Icc a b ⊆ Ioo 0 1 := by
    intro u hu
    rcases hu with ⟨huLo, huHi⟩
    constructor
    · dsimp [a, b] at huLo
      nlinarith [hm₀, hghost.m₀_pos, hrle, hr₀, huLo]
    · dsimp [a, b] at huHi
      nlinarith [hm₁, hghost.m₁_lt_one, hrle, hr₀, huHi]
  have hcenter : zbar ∈ Icc a b := by
    dsimp [a, b]
    constructor <;> linarith
  have hApos : 0 < diagonalAplus ρ γ zbar r := by
    have hAbound := diagonalAplus_bounds ρ γ zbar r hρ hρ1 hγ hγ1
      hwindow zbar hcenter
    have hcenterPos := diagonalSpeedFactor_pos ρ γ zbar hρ hγ
      (lt_trans hghost.m₀_pos hghost.m₀_lt_zbar)
      (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)
    exact lt_of_lt_of_le hcenterPos hAbound
  have hcurv := simpleGhost_curvature_identity τ ρ η γ m₀ zbar m₁ hghost
  have hmag : RtauCurvatureMagnitude τ ρ η γ zbar =
      2 * ghostCurvature τ ρ η γ zbar := by
    change |deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) zbar| =
      2 * ghostCurvature τ ρ η γ zbar
    rw [hcurv.1, abs_of_nonpos]
    · ring
    · nlinarith [hghost.curvature_pos]
  have hbr : 0 < RtauBplus τ ρ η γ zbar r := by
    have hcurvbound := Rtau_curvature_bounds_by_coefficients
      τ ρ η γ zbar r hρ hη hwindowOpen zbar hcenter
    rw [hmag] at hcurvbound
    nlinarith [hghost.curvature_pos, hcurvbound.2]
  have ha : m₀ ≤ a := by
    dsimp [a]
    nlinarith [hm₀, hrle]
  have hb : b ≤ m₁ := by
    dsimp [b]
    nlinarith [hm₁, hrle]
  have hab : a < b := by
    dsimp [a, b]
    linarith
  have hAeps : 0 < S * diagonalAplus ρ γ zbar r := mul_pos hS hApos
  have hdenpos : ∀ u, 0 <
      S * diagonalAplus ρ γ zbar r *
        (eps + RtauBplus τ ρ η γ zbar r * (u - zbar) ^ 2) := by
    intro u
    apply mul_pos hAeps
    have hsq : 0 ≤ (u - zbar) ^ 2 := sq_nonneg _
    positivity
  have hBcont : Continuous B := by
    dsimp [B]
    have hdenCont : Continuous (fun u =>
        S * diagonalAplus ρ γ zbar r *
          (eps + RtauBplus τ ρ η γ zbar r * (u - zbar) ^ 2)) := by
      fun_prop
    exact hdenCont.inv₀ (fun u => (hdenpos u).ne')
  have hKcont : Continuous K := by
    dsimp [K]
    exact diagonalFlightKernel_continuous S τ ρ η γ m₀ zbar m₁ eps
      hS hρ hη hγ heps hghost
  have hBint : IntervalIntegrable B MeasureTheory.volume a b :=
    hBcont.intervalIntegrable (μ := MeasureTheory.volume) a b
  have hKint : IntervalIntegrable K MeasureTheory.volume a b :=
    hKcont.intervalIntegrable (μ := MeasureTheory.volume) a b
  have hcmp : ∀ u ∈ Icc a b, B u ≤ K u := by
    intro u hu
    have huWindow : zbar - r ≤ u ∧ u ≤ zbar + r := by
      simpa [a, b] using hu
    have huState : u ∈ Icc m₀ m₁ := by
      constructor
      · nlinarith [hm₀, hrle, hr₀, huWindow.1]
      · nlinarith [hm₁, hrle, hr₀, huWindow.2]
    have hspeed := diagonalScalarField_le_bottleneck
      S τ ρ η γ m₀ zbar m₁ eps r₀ r u hS hρ hρ1 hγ hγ1 hη hghost
      heps hr₀ hm₀ hm₁ htaylor hr hrle huWindow.1 huWindow.2
    have hfieldpos := diagonalScalarField_pos_on_simpleGhost_interval
      S τ ρ η γ m₀ zbar m₁ eps u hS hρ hγ heps hghost huState.1 huState.2
    have hrecip := (inv_le_inv₀ (hdenpos u) hfieldpos).2 hspeed
    have hk : K u = (diagonalScalarField S τ ρ η γ zbar eps u)⁻¹ := by
      dsimp [K, diagonalFlightKernel]
      rw [diagonalStateClamp_eq_self m₀ m₁ u huState.1 huState.2]
    simpa [B, hk] using hrecip
  have hmiddle := intervalIntegral.integral_mono_on
    (μ := MeasureTheory.volume) (le_of_lt hab) hBint hKint hcmp
  have hleftInt : IntervalIntegrable K MeasureTheory.volume m₀ a :=
    hKcont.intervalIntegrable (μ := MeasureTheory.volume) m₀ a
  have hsum : diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps b =
      diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps a +
        ∫ u in a..b, K u := by
    simpa [K, diagonalFlightTime] using
      (intervalIntegral.integral_add_adjacent_intervals hleftInt hKint).symm
  have hFa : 0 ≤ diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps a :=
    (diagonalFlightTime_bounds S τ ρ η γ m₀ zbar m₁ eps a
      hS hρ hη hγ heps hghost ⟨ha, le_trans (le_of_lt hab) hb⟩).1
  have hmono := diagonalFlightTime_strictMonoOn
    S τ ρ η γ m₀ zbar m₁ eps hS hρ hη hγ heps hghost
  have hfb : diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps b ≤
      diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps := by
    change diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps b ≤
      diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps m₁
    apply hmono.monotoneOn
    · exact ⟨le_trans ha (le_of_lt hab), hb⟩
    · exact ⟨hm₀m₁, le_rfl⟩
    · exact hb
  have htotal : (∫ u in a..b, K u) ≤
      diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps := by
    have hIb : (∫ u in a..b, K u) ≤
        diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps b := by
      linarith
    exact hIb.trans hfb
  exact hmiddle.trans htotal

/-- Exact evaluation of the symmetric quadratic bottleneck integral by a
translation and positive rescaling, followed by the arctangent primitive. -/
theorem diagonalBottleneckIntegral_eq_arctan
    (S A b eps r zbar : ℝ)
    (hS : 0 < S) (hA : 0 < A) (hb : 0 < b)
    (heps : 0 < eps) (hr : 0 < r) :
    (∫ u in zbar - r..zbar + r,
      (S * A * (eps + b * (u - zbar) ^ 2))⁻¹) =
      Real.sqrt (eps / b) *
        ((S * A * eps)⁻¹ *
          (2 * Real.arctan (r / Real.sqrt (eps / b)))) := by
  let c := Real.sqrt (eps / b)
  have hcpos : 0 < c := Real.sqrt_pos.2 (div_pos heps hb)
  have hcne : c ≠ 0 := ne_of_gt hcpos
  have hcsq : c ^ 2 = eps / b := Real.sq_sqrt (div_nonneg heps.le hb.le)
  let f : ℝ → ℝ := fun u => (S * A * (eps + b * (u - zbar) ^ 2))⁻¹
  have hchange :
      c * (∫ x in -r / c..r / c, f (zbar + c * x)) =
        ∫ u in zbar - r..zbar + r, f u := by
    convert (intervalIntegral.smul_integral_comp_add_mul
      (f := f) (c := c) (d := zbar) (a := -r / c) (b := r / c)) using 1
    · congr 1 <;> field_simp [hcne] <;> ring
  have hterm : ∀ x, f (zbar + c * x) =
      (S * A * eps)⁻¹ * (1 + x ^ 2)⁻¹ := by
    intro x
    dsimp [f]
    have hdisp : zbar + c * x - zbar = c * x := by ring
    rw [hdisp]
    have hden : eps + b * (c * x) ^ 2 = eps * (1 + x ^ 2) := by
      have hbc : b * c ^ 2 = eps := by
        rw [hcsq]
        field_simp
      calc
        eps + b * (c * x) ^ 2 = eps + (b * c ^ 2) * x ^ 2 := by ring
        _ = eps * (1 + x ^ 2) := by rw [hbc]; ring
    rw [hden]
    have hSA : S * A ≠ 0 := ne_of_gt (mul_pos hS hA)
    have h1x : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp [hSA, ne_of_gt heps, h1x]
  have hfun :
      (fun x => f (zbar + c * x)) =
        (fun x => (S * A * eps)⁻¹ * (1 + x ^ 2)⁻¹) :=
    funext hterm
  have hinner :
      (∫ x in -r / c..r / c, f (zbar + c * x)) =
        (S * A * eps)⁻¹ *
          ∫ x in -r / c..r / c, (1 + x ^ 2)⁻¹ := by
    rw [hfun, intervalIntegral.integral_const_mul]
  have hbase' :
      (∫ x in -r / c..r / c, (1 + x ^ 2)⁻¹) =
        2 * Real.arctan (r / c) := by
    calc
      (∫ x in -r / c..r / c, (1 + x ^ 2)⁻¹) =
          Real.arctan (r / c) - Real.arctan (-r / c) := by
            convert (integral_inv_sq_add_sq (a := -r / c) (b := r / c)
              one_ne_zero) using 1 <;> norm_num
      _ = 2 * Real.arctan (r / c) := by
        rw [show -r / c = -(r / c) by ring, Real.arctan_neg]
        ring
  calc
    (∫ u in zbar - r..zbar + r, f u) =
        c * (∫ x in -r / c..r / c, f (zbar + c * x)) := hchange.symm
    _ = c * ((S * A * eps)⁻¹ *
        ∫ x in -r / c..r / c, (1 + x ^ 2)⁻¹) := by rw [hinner]
    _ = c * ((S * A * eps)⁻¹ *
        (2 * Real.arctan (r / c))) := by rw [hbase']
    _ = Real.sqrt (eps / b) *
        ((S * A * eps)⁻¹ *
          (2 * Real.arctan (r / Real.sqrt (eps / b)))) := by
            rfl

/-- After multiplying by `sqrt eps`, the actual bottleneck integral has the
manuscript's finite-window arctangent limit. -/
theorem diagonalBottleneckIntegral_scaled_tendsto
    (S A b r zbar : ℝ) (hS : 0 < S) (hA : 0 < A)
    (hb : 0 < b) (hr : 0 < r) :
    Filter.Tendsto
      (fun eps : ℝ => Real.sqrt eps *
        ∫ u in zbar - r..zbar + r,
          (S * A * (eps + b * (u - zbar) ^ 2))⁻¹)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.pi / (S * A * Real.sqrt b))) := by
  have hlimit := local_bottleneck_constant_limit S A r b hr hb
  have heq :
      (fun eps : ℝ => Real.sqrt eps *
        ∫ u in zbar - r..zbar + r,
          (S * A * (eps + b * (u - zbar) ^ 2))⁻¹) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun eps : ℝ => (2 * Real.arctan (r * Real.sqrt (b / eps))) /
        (S * A * Real.sqrt b)) := by
    filter_upwards [eventually_mem_nhdsWithin] with eps heps
    have hexact := diagonalBottleneckIntegral_eq_arctan S A b eps r zbar
      hS hA hb heps hr
    have hroot :
        Real.sqrt (eps / b) = Real.sqrt eps / Real.sqrt b :=
      Real.sqrt_div heps.le b
    have harg :
        r / Real.sqrt (eps / b) = r * Real.sqrt (b / eps) := by
      rw [Real.sqrt_div heps.le b, Real.sqrt_div hb.le eps]
      have hεroot : Real.sqrt eps ≠ 0 := (Real.sqrt_pos.2 heps).ne'
      have hbroot : Real.sqrt b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
      field_simp [hεroot, hbroot]
    have harg' : r / (Real.sqrt eps / Real.sqrt b) =
        r * Real.sqrt (b / eps) := by
      calc
        r / (Real.sqrt eps / Real.sqrt b) =
            r / Real.sqrt (eps / b) := by rw [← hroot]
        _ = r * Real.sqrt (b / eps) := harg
    rw [hexact, hroot, harg']
    have hεroot : Real.sqrt eps ≠ 0 := (Real.sqrt_pos.2 heps).ne'
    have hbroot : Real.sqrt b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
    have hSA : S * A ≠ 0 := ne_of_gt (mul_pos hS hA)
    have heps' : 0 < eps := heps
    have hsquare : Real.sqrt eps ^ 2 = eps := Real.sq_sqrt heps'.le
    have hcoef :
        Real.sqrt eps * (Real.sqrt eps / Real.sqrt b) *
          (S * A * eps)⁻¹ = (S * A * Real.sqrt b)⁻¹ := by
      field_simp [hεroot, hbroot, hSA, ne_of_gt heps']
      rw [hsquare]
    calc
      Real.sqrt eps *
          (Real.sqrt eps / Real.sqrt b *
            ((S * A * eps)⁻¹ *
              (2 * Real.arctan (r * Real.sqrt (b / eps))))) =
        (Real.sqrt eps * (Real.sqrt eps / Real.sqrt b) *
          (S * A * eps)⁻¹) *
          (2 * Real.arctan (r * Real.sqrt (b / eps))) := by ring
      _ = (S * A * Real.sqrt b)⁻¹ *
          (2 * Real.arctan (r * Real.sqrt (b / eps))) := by rw [hcoef]
      _ = (2 * Real.arctan (r * Real.sqrt (b / eps))) /
          (S * A * Real.sqrt b) := by rw [div_eq_mul_inv]; ring
  exact Filter.Tendsto.congr' heq.symm hlimit

/-- A passage-time lower bound inherited from an actual bottleneck integral
passes to the liminf after the exact arctangent scaling. -/
theorem eventually_scaled_duration_ge_of_bottleneck
    (S A b r zbar : ℝ) (hS : 0 < S) (hA : 0 < A)
    (hb : 0 < b) (hr : 0 < r) (duration : ℝ → ℝ)
    (hpass : ∀ eps, 0 < eps →
      (∫ u in zbar - r..zbar + r,
        (S * A * (eps + b * (u - zbar) ^ 2))⁻¹) ≤ duration eps) :
    ∀ c, c < Real.pi / (S * A * Real.sqrt b) →
      ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ),
        c ≤ Real.sqrt eps * duration eps := by
  let localLimit := Real.pi / (S * A * Real.sqrt b)
  let scaledIntegral := fun eps : ℝ => Real.sqrt eps *
    ∫ u in zbar - r..zbar + r,
      (S * A * (eps + b * (u - zbar) ^ 2))⁻¹
  let scaledDuration := fun eps : ℝ => Real.sqrt eps * duration eps
  have hlimit : Filter.Tendsto scaledIntegral
      (𝓝[>] (0 : ℝ)) (𝓝 localLimit) := by
    simpa [scaledIntegral, localLimit] using
      diagonalBottleneckIntegral_scaled_tendsto S A b r zbar hS hA hb hr
  have hpos : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), 0 < eps := by
    filter_upwards [eventually_mem_nhdsWithin] with eps heps
    exact heps
  have hlower : ∀ c, c < localLimit →
      ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), c ≤ scaledDuration eps := by
    intro c hc
    have hevent : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ),
        c < scaledIntegral eps :=
      hlimit.eventually (Ioi_mem_nhds hc)
    filter_upwards [hevent, hpos] with eps hεint hε
    have hmul := mul_le_mul_of_nonneg_left (hpass eps hε)
      (Real.sqrt_nonneg eps)
    exact (le_of_lt hεint).trans (by simpa [scaledIntegral, scaledDuration] using hmul)
  intro c hc
  exact hlower c hc

/-- The actual manuscript diagonal passage time has, on each admissible
window, the sharp fixed-window lower asymptotic bound. -/
theorem diagonalPassageDuration_lower_asymptotic
    (S τ ρ η γ m₀ zbar m₁ r₀ r : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hr₀ : 0 < r₀) (hm₀ : m₀ < zbar - 2 * r₀)
    (hm₁ : zbar + 2 * r₀ < m₁)
    (htaylor : ∀ s, 0 < s → s ≤ r₀ →
      ∀ z, zbar - s ≤ z → z ≤ zbar + s →
        RtauBminus τ ρ η γ zbar s * (z - zbar) ^ 2 ≤
            Rtau τ ρ η γ zbar - Rtau τ ρ η γ z ∧
          Rtau τ ρ η γ zbar - Rtau τ ρ η γ z ≤
            RtauBplus τ ρ η γ zbar s * (z - zbar) ^ 2)
    (hr : 0 < r) (hrle : r ≤ r₀) :
    ∀ c, c < Real.pi /
        (S * diagonalAplus ρ γ zbar r *
          Real.sqrt (RtauBplus τ ρ η γ zbar r)) →
      ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ),
        c ≤ Real.sqrt eps *
          diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps := by
  have hwindow : Icc (zbar - r) (zbar + r) ⊆ Ioo 0 1 := by
    intro u hu
    constructor
    · have hlow : m₀ < zbar - 2 * r₀ := hm₀
      have hu' : zbar - r ≤ u := hu.1
      nlinarith [hghost.m₀_pos, hrle, hr₀]
    · have hhigh : zbar + 2 * r₀ < m₁ := hm₁
      have hu' : u ≤ zbar + r := hu.2
      nlinarith [hghost.m₁_lt_one, hrle, hr₀]
  have hcenter : zbar ∈ Icc (zbar - r) (zbar + r) := by
    constructor <;> linarith [hr]
  have hwindow01 : Icc (zbar - r) (zbar + r) ⊆ Icc 0 1 := by
    intro u hu
    exact ⟨le_of_lt (hwindow hu).1, le_of_lt (hwindow hu).2⟩
  have hzbar : 0 < zbar :=
    lt_trans hghost.m₀_pos hghost.m₀_lt_zbar
  have hzbar1 : zbar < 1 :=
    lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one
  have hfactor : 0 < diagonalSpeedFactor ρ γ zbar :=
    diagonalSpeedFactor_pos ρ γ zbar hρ hγ hzbar hzbar1
  have hApos : 0 < diagonalAplus ρ γ zbar r := by
    have hAbound := diagonalAplus_bounds ρ γ zbar r hρ hρ1 hγ hγ1
      hwindow01 zbar hcenter
    exact lt_of_lt_of_le hfactor hAbound
  have hcurv := simpleGhost_curvature_identity τ ρ η γ m₀ zbar m₁ hghost
  have hmag : RtauCurvatureMagnitude τ ρ η γ zbar =
      2 * ghostCurvature τ ρ η γ zbar := by
    change |deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) zbar| =
      2 * ghostCurvature τ ρ η γ zbar
    rw [hcurv.1, abs_of_nonpos]
    · ring
    · nlinarith [hghost.curvature_pos]
  have hbpos : 0 < RtauBplus τ ρ η γ zbar r := by
    have hcurvbound := Rtau_curvature_bounds_by_coefficients
      τ ρ η γ zbar r hρ hη hwindow zbar hcenter
    rw [hmag] at hcurvbound
    nlinarith [hghost.curvature_pos, hcurvbound.2]
  apply eventually_scaled_duration_ge_of_bottleneck
    S (diagonalAplus ρ γ zbar r) (RtauBplus τ ρ η γ zbar r)
    r zbar hS hApos hbpos hr
    (diagonalPassageDuration S τ ρ η γ m₀ zbar m₁)
  intro eps heps
  exact diagonalPassageDuration_ge_bottleneck_integral
    S τ ρ η γ m₀ zbar m₁ eps r₀ r
    hS hρ hρ1 hγ hγ1 hη hghost heps hr₀ hm₀ hm₁ htaylor hr hrle

/-- Sharp constant from Theorem 10.3. -/
noncomputable def κStar (S zbar Γbar b : ℝ) : ℝ :=
  Real.pi / (S * zbar * (1-zbar)^2 * Γbar * Real.sqrt b)

/-- The exact fixed-window lower coefficient converges to the manuscript
sharp constant as the window shrinks. -/
theorem diagonalLowerCoefficient_tendsto
    (S τ ρ η γ m₀ zbar m₁ : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    Filter.Tendsto
      (fun r : ℝ => Real.pi /
        (S * diagonalAplus ρ γ zbar r *
          Real.sqrt (RtauBplus τ ρ η γ zbar r)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (κStar S zbar (Gamma ρ γ zbar)
        (ghostCurvature τ ρ η γ zbar))) := by
  have hzbar : 0 < zbar :=
    lt_trans hghost.m₀_pos hghost.m₀_lt_zbar
  have hzbar1 : zbar < 1 :=
    lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one
  have hA := diagonalAplus_tendsto ρ γ zbar hρ hρ1 hγ hγ1 hzbar hzbar1
  have hB := (simpleGhost_Rtau_curvature_coefficients_tendsto
    τ ρ η γ m₀ zbar m₁ hρ hη hghost).2
  have hroot := (Real.continuous_sqrt.continuousAt).tendsto.comp hB
  have hdenom : Filter.Tendsto
      (fun r : ℝ => S * (diagonalAplus ρ γ zbar r *
        Real.sqrt (RtauBplus τ ρ η γ zbar r)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (S * (diagonalSpeedFactor ρ γ zbar *
        Real.sqrt (ghostCurvature τ ρ η γ zbar)))) := by
    exact (hA.mul hroot).const_mul S
  have hdenompos : 0 <
      S * (diagonalSpeedFactor ρ γ zbar *
        Real.sqrt (ghostCurvature τ ρ η γ zbar)) := by
    have hfactor := diagonalSpeedFactor_pos ρ γ zbar hρ hγ hzbar hzbar1
    exact mul_pos hS (mul_pos hfactor
      (Real.sqrt_pos.2 hghost.curvature_pos))
  have hquot := (tendsto_const_nhds : Filter.Tendsto
      (fun _ : ℝ => Real.pi) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi)).div
        hdenom (ne_of_gt hdenompos)
  have hfun :
      (fun r : ℝ => Real.pi /
        (S * (diagonalAplus ρ γ zbar r *
          Real.sqrt (RtauBplus τ ρ η γ zbar r)))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun r : ℝ => Real.pi /
        (S * diagonalAplus ρ γ zbar r *
          Real.sqrt (RtauBplus τ ρ η γ zbar r))) := by
    filter_upwards [] with r
    congr 1
    ring
  have hquot' := Filter.Tendsto.congr' hfun hquot
  simpa [κStar, diagonalSpeedFactor, mul_assoc] using hquot'

/-- The actual diagonal passage time has the manuscript's sharp
small-`epsilon` lower bound, stated in the eventual form equivalent to a
liminf inequality. -/
theorem diagonalPassageDuration_ge_kappa_eventually
    (S τ ρ η γ m₀ zbar m₁ : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    ∀ c, c < κStar S zbar (Gamma ρ γ zbar)
        (ghostCurvature τ ρ η γ zbar) →
      ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ),
        c ≤ Real.sqrt eps *
          diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps := by
  obtain ⟨r₀, hr₀, hm₀, hm₁, htaylor⟩ :=
    simpleGhost_Rtau_taylor_bounds τ ρ η γ m₀ zbar m₁ hρ hη hghost
  have hlimit := diagonalLowerCoefficient_tendsto
    S τ ρ η γ m₀ zbar m₁ hS hρ hρ1 hγ hγ1 hη hghost
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ≤ r₀ :=
    (eventually_lt_nhds hr₀).filter_mono nhdsWithin_le_nhds |>.mono
      (fun _ hr => le_of_lt hr)
  intro c hc
  have hcoef : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      c < Real.pi /
        (S * diagonalAplus ρ γ zbar r *
          Real.sqrt (RtauBplus τ ρ η γ zbar r)) :=
    hlimit.eventually (Ioi_mem_nhds (by simpa [κStar, diagonalSpeedFactor,
      mul_assoc] using hc))
  obtain ⟨r, ⟨hcr, hrle⟩, hrpos⟩ :=
    (hcoef.and hsmall).and eventually_mem_nhdsWithin |>.exists
  have hrle' : r ≤ r₀ := hrle
  have hwindowLower := diagonalPassageDuration_lower_asymptotic
    S τ ρ η γ m₀ zbar m₁ r₀ r hS hρ hρ1 hγ hγ1 hη hghost
    hr₀ hm₀ hm₁ htaylor hrpos hrle'
  exact hwindowLower c hcr

/-- Square the nonnegative bottleneck displacement in the lower bound. -/
theorem displacement_square (u zbar r : ℝ)
    (hu1 : zbar-r ≤ u) (hu2 : u ≤ zbar+r) :
    (u-zbar)^2 ≤ r^2 := by
  nlinarith

/-- Occupation-time change of variables for an absolutely continuous
nondecreasing path. The measurable visit set may be disconnected. The lower
speed condition is needed only almost everywhere on that set. -/
theorem measurable_occupation_time_le_of_potential
    (q F f : ℝ → ℝ) (a b : ℝ) (E : Set ℝ) (K : NNReal)
    (hab : a ≤ b)
    (hqac : AbsolutelyContinuousOnInterval q a b)
    (hqmono : MonotoneOn q (Icc a b))
    (hEmeas : MeasurableSet E)
    (hEsub : E ⊆ Ioo a b)
    (hFlip : LipschitzOnWith K F (Icc (q a) (q b)))
    (hFder : ∀ x ∈ Icc (q a) (q b), HasDerivAt F (f x) x)
    (hf_nonneg : ∀ x ∈ Icc (q a) (q b), 0 ≤ f x)
    (hspeed : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ E → 1 ≤ f (q t) * deriv q t) :
    MeasureTheory.volume.real E ≤ F (q b) - F (q a) := by
  let H : ℝ → ℝ := F ∘ q
  have hqmaps : MapsTo q (Icc a b) (Icc (q a) (q b)) := by
    intro t ht
    constructor
    · exact hqmono (a := a) (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
        (b := t) ht ht.1
    · exact hqmono (a := t) ht (b := b)
        (show b ∈ Icc a b from ⟨hab, le_rfl⟩) ht.2
  have hHac : AbsolutelyContinuousOnInterval H a b := by
    dsimp [H]
    exact hFlip.comp_absolutelyContinuousOnInterval
      (by simpa [uIcc_of_le hab] using hqmaps) hqac
  have hHderiv : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Icc a b →
        deriv H t = f (q t) * deriv q t := by
    filter_upwards [hqac.ae_differentiableAt] with t htdiff ht
    have htU : t ∈ uIcc a b := by
      rwa [uIcc_of_le hab]
    have hqhas := (htdiff htU).hasDerivAt
    have hFhas := hFder (q t) (hqmaps ht)
    have hchain := hFhas.comp t hqhas
    change deriv (F ∘ q) t = f (q t) * deriv q t
    exact hchain.deriv
  have hqderiv_nonneg : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Ioc a b → 0 ≤ deriv q t := by
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume a,
      MeasureTheory.Measure.ae_ne MeasureTheory.volume b] with t hta htb ht
    have htb' : t < b := lt_of_le_of_ne ht.2 htb
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 htb')]
    exact hqmono.derivWithin_nonneg
  have hHderiv_nonneg : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Ioc a b → 0 ≤ deriv H t := by
    filter_upwards [hHderiv, hqderiv_nonneg] with t hcomp hqnonneg ht
    rw [hcomp (Ioc_subset_Icc_self ht)]
    exact mul_nonneg (hf_nonneg (q t) (hqmaps (Ioc_subset_Icc_self ht)))
      (hqnonneg ht)
  have hEderiv_lower : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ E → 1 ≤ deriv H t := by
    filter_upwards [hHderiv, hspeed] with t hcomp hlow ht
    rw [hcomp (Ioo_subset_Icc_self (hEsub ht))]
    exact hlow ht
  have hEsubIcc : E ⊆ Icc a b :=
    fun t ht => Ioo_subset_Icc_self (hEsub ht)
  have hEsubIoc : E ⊆ Ioc a b := by
    intro t ht
    exact ⟨(hEsub ht).1, (hEsub ht).2.le⟩
  have hEfinite : MeasureTheory.volume E < ⊤ :=
    MeasureTheory.measure_lt_top_of_subset hEsubIcc
      (measure_Icc_lt_top (μ := MeasureTheory.volume)).ne
  have hconstE : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ))
      E MeasureTheory.volume :=
    MeasureTheory.integrableOn_const hEfinite.ne
  have hHderivIcc : MeasureTheory.IntegrableOn (deriv H)
      (Icc a b) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      hHac.intervalIntegrable_deriv
  have hHderivE := hHderivIcc.mono_set hEsubIcc
  have hEintegral :
      (∫ t in E, (1 : ℝ) ∂MeasureTheory.volume) ≤
        ∫ t in E, deriv H t ∂MeasureTheory.volume :=
    MeasureTheory.setIntegral_mono_on_ae
      (hf := hconstE) (hg := hHderivE) hEmeas hEderiv_lower
  have hEconstant :
      (∫ t in E, (1 : ℝ) ∂MeasureTheory.volume) =
        MeasureTheory.volume.real E := by
    rw [MeasureTheory.setIntegral_const]
    simp
  have hHderivIoc := hHderivIcc.mono_set Ioc_subset_Icc_self
  have hEsubIocAE : E ≤ᵐ[MeasureTheory.volume] Ioc a b :=
    Filter.Eventually.of_forall hEsubIoc
  have hHderiv_nonnegIoc :
      0 ≤ᵐ[MeasureTheory.volume.restrict (Ioc a b)] deriv H :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 hHderiv_nonneg
  have hEtoIoc :
      (∫ t in E, deriv H t ∂MeasureTheory.volume) ≤
        ∫ t in Ioc a b, deriv H t ∂MeasureTheory.volume :=
    MeasureTheory.setIntegral_mono_set hHderivIoc hHderiv_nonnegIoc
      hEsubIocAE
  have hFTC :
      (∫ t in Ioc a b, deriv H t ∂MeasureTheory.volume) =
        F (q b) - F (q a) := by
    rw [← intervalIntegral.integral_of_le hab]
    simpa [H] using hHac.integral_deriv_eq_sub
  calc
    MeasureTheory.volume.real E =
        ∫ t in E, (1 : ℝ) ∂MeasureTheory.volume := hEconstant.symm
    _ ≤ ∫ t in E, deriv H t ∂MeasureTheory.volume := hEintegral
    _ ≤ ∫ t in Ioc a b, deriv H t ∂MeasureTheory.volume := hEtoIoc
    _ = F (q b) - F (q a) := hFTC

/-- The arctangent primitive for a quadratic bottleneck speed. -/
noncomputable def quadraticBottleneckPotential
    (c eps beta zbar x : ℝ) : ℝ :=
  (c * eps * Real.sqrt (beta / eps))⁻¹ *
    Real.arctan ((x - zbar) * Real.sqrt (beta / eps))

theorem quadraticBottleneckPotential_hasDerivAt
    (c eps beta zbar x : ℝ)
    (hc : 0 < c) (heps : 0 < eps) (hbeta : 0 < beta) :
    HasDerivAt (quadraticBottleneckPotential c eps beta zbar)
      (c * (eps + beta * (x - zbar) ^ 2))⁻¹ x := by
  let s := Real.sqrt (beta / eps)
  have hspos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 (div_pos hbeta heps)
  have hsquare : s ^ 2 = beta / eps := by
    dsimp [s]
    exact Real.sq_sqrt (div_nonneg hbeta.le heps.le)
  have harg : HasDerivAt (fun u : ℝ => (u - zbar) * s) s x := by
    convert (hasDerivAt_id x).sub_const zbar |>.mul_const s using 1 <;> simp
  have harctan :=
    (Real.hasDerivAt_arctan ((x - zbar) * s)).comp x harg
  have hscaled := harctan.const_mul (c * eps * s)⁻¹
  have hden : 1 + ((x - zbar) * s) ^ 2 =
      (eps + beta * (x - zbar) ^ 2) / eps := by
    rw [mul_pow, hsquare]
    field_simp [heps.ne']
    <;> ring
  have hderiv :
      (c * eps * s)⁻¹ *
          (1 / (1 + ((x - zbar) * s) ^ 2)) * s =
        (c * (eps + beta * (x - zbar) ^ 2))⁻¹ := by
    rw [hden]
    field_simp [hc.ne', heps.ne']
    <;> ring
  change HasDerivAt
    (fun u : ℝ => (c * eps * Real.sqrt (beta / eps))⁻¹ *
      Real.arctan ((u - zbar) * Real.sqrt (beta / eps)))
    (c * (eps + beta * (x - zbar) ^ 2))⁻¹ x
  convert hscaled using 1
  · rfl
  · simpa [mul_assoc] using hderiv.symm

/-- Occupation-time bound for the quadratic speed in Theorem 10.3. The visit
set is arbitrary measurable (so it may be disconnected); only absolute
continuity and monotonicity of the path are used. -/
theorem quadratic_occupation_time_bound
    (q : ℝ → ℝ) (a b : ℝ) (E : Set ℝ)
    (c eps beta zbar : ℝ)
    (hab : a ≤ b)
    (hc : 0 < c) (heps : 0 < eps) (hbeta : 0 < beta)
    (hqac : AbsolutelyContinuousOnInterval q a b)
    (hqmono : MonotoneOn q (Icc a b))
    (hEmeas : MeasurableSet E)
    (hEsub : E ⊆ Ioo a b)
    (hvelocity : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ E →
        c * (eps + beta * (q t - zbar) ^ 2) ≤ deriv q t) :
    MeasureTheory.volume.real E ≤
      Real.pi / (c * Real.sqrt (beta * eps)) := by
  let F := quadraticBottleneckPotential c eps beta zbar
  let f := fun x : ℝ => (c * (eps + beta * (x - zbar) ^ 2))⁻¹
  have hFderivAt : ∀ x, HasDerivAt F (f x) x := by
    intro x
    exact quadraticBottleneckPotential_hasDerivAt c eps beta zbar x
      hc heps hbeta
  have hFlip : LipschitzOnWith (c * eps)⁻¹.toNNReal F
      (Icc (q a) (q b)) :=
    (convex_Icc (q a) (q b)).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ => (hFderivAt x).differentiableAt)
      (by
        intro x hx
        have hfx : 0 ≤ f x := by
          dsimp [f]
          positivity
        have hfx_upper : f x ≤ (c * eps)⁻¹ := by
          dsimp [f]
          apply (inv_le_inv₀
            (by positivity : 0 < c * (eps + beta * (x - zbar) ^ 2))
            (mul_pos hc heps)).2
          nlinarith [mul_nonneg (mul_nonneg hc.le hbeta.le)
            (sq_nonneg (x - zbar))]
        rw [(hFderivAt x).deriv, Real.nnNorm_of_nonneg hfx]
        apply NNReal.coe_le_coe.mp
        change f x ≤ (((c * eps)⁻¹).toNNReal : ℝ)
        rw [Real.coe_toNNReal _ (le_of_lt (inv_pos.mpr (mul_pos hc heps)))]
        exact hfx_upper)
  have hFder : ∀ x ∈ Icc (q a) (q b), HasDerivAt F (f x) x := by
    intro x hx
    exact quadraticBottleneckPotential_hasDerivAt c eps beta zbar x
      hc heps hbeta
  have hf_nonneg : ∀ x ∈ Icc (q a) (q b), 0 ≤ f x := by
    intro x hx
    dsimp [f]
    positivity
  have hspeed : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ E → 1 ≤ f (q t) * deriv q t := by
    filter_upwards [hvelocity] with t hvel ht
    have hden : 0 < c * (eps + beta * (q t - zbar) ^ 2) := by positivity
    have hmul :
        1 ≤ (c * (eps + beta * (q t - zbar) ^ 2))⁻¹ * deriv q t := by
      calc
        1 = (c * (eps + beta * (q t - zbar) ^ 2))⁻¹ *
            (c * (eps + beta * (q t - zbar) ^ 2)) := by
              field_simp
        _ ≤ (c * (eps + beta * (q t - zbar) ^ 2))⁻¹ * deriv q t :=
          mul_le_mul_of_nonneg_left (hvel ht)
            (inv_nonneg.mpr hden.le)
    simpa [f] using hmul
  have hocc := measurable_occupation_time_le_of_potential q F f a b E
    ((c * eps)⁻¹).toNNReal
    hab hqac hqmono hEmeas hEsub hFlip hFder hf_nonneg hspeed
  have hspos : 0 < Real.sqrt (beta / eps) :=
    Real.sqrt_pos.2 (div_pos hbeta heps)
  have hroot :
      eps * Real.sqrt (beta / eps) = Real.sqrt (beta * eps) := by
    have hsq :
        (eps * Real.sqrt (beta / eps)) ^ 2 =
          (Real.sqrt (beta * eps)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hbeta.le heps.le),
        Real.sq_sqrt (mul_nonneg hbeta.le heps.le)]
      field_simp [heps.ne']
      <;> ring
    have hleft : 0 < eps * Real.sqrt (beta / eps) :=
      mul_pos heps hspos
    have hright : 0 < Real.sqrt (beta * eps) :=
      Real.sqrt_pos.2 (mul_pos hbeta heps)
    nlinarith
  have hden :
      c * eps * Real.sqrt (beta / eps) = c * Real.sqrt (beta * eps) := by
    rw [← hroot]
    ring
  have hArctanDiff :
      Real.arctan ((q b - zbar) * Real.sqrt (beta / eps)) -
        Real.arctan ((q a - zbar) * Real.sqrt (beta / eps)) < Real.pi := by
    linarith [Real.arctan_lt_pi_div_two
        ((q b - zbar) * Real.sqrt (beta / eps)),
      Real.neg_pi_div_two_lt_arctan
        ((q a - zbar) * Real.sqrt (beta / eps))]
  have hscale : 0 < (c * eps * Real.sqrt (beta / eps))⁻¹ := by
    apply inv_pos.mpr
    exact mul_pos (mul_pos hc heps) hspos
  have hpotential :
      F (q b) - F (q a) ≤
        Real.pi / (c * Real.sqrt (beta * eps)) := by
    calc
      F (q b) - F (q a) =
          (c * eps * Real.sqrt (beta / eps))⁻¹ *
            (Real.arctan ((q b - zbar) * Real.sqrt (beta / eps)) -
              Real.arctan ((q a - zbar) * Real.sqrt (beta / eps))) := by
                simp [F, quadraticBottleneckPotential]
                ring
      _ ≤ (c * eps * Real.sqrt (beta / eps))⁻¹ * Real.pi :=
        mul_le_mul_of_nonneg_left hArctanDiff.le hscale.le
      _ = Real.pi / (c * Real.sqrt (beta * eps)) := by
        rw [hden]
        ring
  exact hocc.trans hpotential

/-- At a tie, the minimum of two differentiable scalar paths is
differentiable when their derivatives agree. -/
private theorem hasDerivAt_min_of_eq_deriv
    (f g : ℝ → ℝ) (x d : ℝ)
    (hf : HasDerivAt f d x) (hg : HasDerivAt g d x)
    (hfg : f x = g x) :
    HasDerivAt (fun t => min (f t) (g t)) d x := by
  have hfslope := hasDerivAt_iff_tendsto_slope.mp hf
  have hgslope := hasDerivAt_iff_tendsto_slope.mp hg
  apply hasDerivAt_iff_tendsto_slope.mpr
  rw [tendsto_order]
  constructor
  · intro a ha
    have hfa := (tendsto_order.mp hfslope).1 a ha
    have hga := (tendsto_order.mp hgslope).1 a ha
    filter_upwards [self_mem_nhdsWithin, hfa, hga] with y hy hfy hgy
    have hfy' : a < (y - x)⁻¹ * (f y - f x) := by
      simpa [slope, smul_eq_mul, vsub_eq_sub] using hfy
    have hgy' : a < (y - x)⁻¹ * (g y - f x) := by
      simpa [slope, smul_eq_mul, vsub_eq_sub, hfg] using hgy
    simp only [slope, smul_eq_mul, vsub_eq_sub]
    have hbase : min (f x) (g x) = f x := by rw [hfg, min_self]
    rw [hbase]
    have htrans :
        min (f y - f x) (g y - f x) = min (f y) (g y) - f x :=
      min_sub_sub_right _ _ _
    rw [← htrans]
    by_cases hxy : x < y
    · have hden : 0 ≤ (y - x)⁻¹ :=
        inv_nonneg.mpr (sub_nonneg.mpr hxy.le)
      have hmul :
          (y - x)⁻¹ * min (f y - f x) (g y - f x) =
            min ((y - x)⁻¹ * (f y - f x))
              ((y - x)⁻¹ * (g y - f x)) :=
        mul_min_of_nonneg _ _ hden
      rw [hmul]
      exact lt_min_iff.mpr ⟨hfy', hgy'⟩
    · have hyne : y ≠ x := by simpa using hy
      have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hxy) hyne
      have hden : (y - x)⁻¹ ≤ 0 :=
        inv_nonpos.mpr (sub_nonpos.mpr hyx.le)
      have hmul : (y - x)⁻¹ * min (f y - f x) (g y - f x) =
          max ((y - x)⁻¹ * (f y - f x))
          ((y - x)⁻¹ * (g y - f x)) := by
        simpa [smul_eq_mul] using
          (smul_min_of_nonpos hden (f y - f x) (g y - f x))
      rw [hmul]
      exact lt_max_iff.mpr (Or.inl hfy')
  · intro b hb
    have hfa := (tendsto_order.mp hfslope).2 b hb
    have hga := (tendsto_order.mp hgslope).2 b hb
    filter_upwards [self_mem_nhdsWithin, hfa, hga] with y hy hfy hgy
    have hfy' : (y - x)⁻¹ * (f y - f x) < b := by
      simpa [slope, smul_eq_mul, vsub_eq_sub] using hfy
    have hgy' : (y - x)⁻¹ * (g y - f x) < b := by
      simpa [slope, smul_eq_mul, vsub_eq_sub, hfg] using hgy
    simp only [slope, smul_eq_mul, vsub_eq_sub]
    have hbase : min (f x) (g x) = f x := by rw [hfg, min_self]
    rw [hbase]
    have htrans :
        min (f y - f x) (g y - f x) = min (f y) (g y) - f x :=
      min_sub_sub_right _ _ _
    rw [← htrans]
    by_cases hxy : x < y
    · have hden : 0 ≤ (y - x)⁻¹ :=
        inv_nonneg.mpr (sub_nonneg.mpr hxy.le)
      have hmul :
          (y - x)⁻¹ * min (f y - f x) (g y - f x) =
            min ((y - x)⁻¹ * (f y - f x))
              ((y - x)⁻¹ * (g y - f x)) :=
        mul_min_of_nonneg _ _ hden
      rw [hmul]
      exact min_lt_iff.mpr (Or.inl hfy')
    · have hyne : y ≠ x := by simpa using hy
      have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hxy) hyne
      have hden : (y - x)⁻¹ ≤ 0 :=
        inv_nonpos.mpr (sub_nonpos.mpr hyx.le)
      have hmul : (y - x)⁻¹ * min (f y - f x) (g y - f x) =
          max ((y - x)⁻¹ * (f y - f x))
          ((y - x)⁻¹ * (g y - f x)) := by
        simpa [smul_eq_mul] using
          (smul_min_of_nonpos hden (f y - f x) (g y - f x))
      rw [hmul]
      exact max_lt_iff.mpr ⟨hfy', hgy'⟩

/-- A differentiable path satisfying the exact planar equation (2.4) on a
closed time interval. -/
def SatisfiesPlanarODEOn
    (S τ ρ η γ C : ℝ) (p : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b,
    HasDerivAt p (planarVectorField S τ ρ η γ C (p t).1 (p t).2) t

theorem planarVectorField_coordinates_equal_on_diagonal
    (S τ ρ η γ C z : ℝ) :
    (planarVectorField S τ ρ η γ C z z).1 =
      (planarVectorField S τ ρ η γ C z z).2 := by
  rfl

theorem planarODEOn_fst_hasDerivAt
    (S τ ρ η γ C : ℝ) (p : ℝ → ℝ × ℝ) (a b t : ℝ)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ C p a b)
    (ht : t ∈ Icc a b) :
    HasDerivAt (fun u => (p u).1)
      (planarVectorField S τ ρ η γ C (p t).1 (p t).2).1 t := by
  have hp := htraj t ht
  have hproj := (hasFDerivAt_fst.comp t hp.hasFDerivAt).hasDerivAt
  simpa [Function.comp_def] using hproj

theorem planarODEOn_snd_hasDerivAt
    (S τ ρ η γ C : ℝ) (p : ℝ → ℝ × ℝ) (a b t : ℝ)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ C p a b)
    (ht : t ∈ Icc a b) :
    HasDerivAt (fun u => (p u).2)
      (planarVectorField S τ ρ η γ C (p t).1 (p t).2).2 t := by
  have hp := htraj t ht
  have hproj := (hasFDerivAt_snd.comp t hp.hasFDerivAt).hasDerivAt
  simpa [Function.comp_def] using hproj

/-- The minimum-coordinate path has the exact active-coordinate derivative
at every interior time. At ties, symmetry of the actual vector field makes
the two coordinate derivatives equal, so no arbitrary tie-breaking is used. -/
theorem planarODEOn_min_hasDerivAt
    (S τ ρ η γ C : ℝ) (p : ℝ → ℝ × ℝ) (a b t : ℝ)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ C p a b)
    (ht : t ∈ Icc a b) :
    HasDerivAt (fun u => min (p u).1 (p u).2)
      (if (p t).1 ≤ (p t).2 then
        (planarVectorField S τ ρ η γ C (p t).1 (p t).2).1
      else
        (planarVectorField S τ ρ η γ C (p t).1 (p t).2).2) t := by
  have hfst := planarODEOn_fst_hasDerivAt S τ ρ η γ C p a b t htraj ht
  have hsnd := planarODEOn_snd_hasDerivAt S τ ρ η γ C p a b t htraj ht
  by_cases hlt : (p t).1 < (p t).2
  · have hcont := hsnd.continuousAt.sub hfst.continuousAt
    have hevent : ∀ᶠ u in 𝓝 t, (p u).1 < (p u).2 :=
    (hcont.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))).mono
      (fun _ hu => sub_pos.mp hu)
    have hEq : (fun u => min (p u).1 (p u).2) =ᶠ[𝓝 t]
        (fun u => (p u).1) := by
      filter_upwards [hevent] with u hu
      exact min_eq_left hu.le
    have hmin := hfst.congr_of_eventuallyEq hEq
    have hle : (p t).1 ≤ (p t).2 := le_of_lt hlt
    have hcoeff :
        (if (p t).1 ≤ (p t).2 then
          (planarVectorField S τ ρ η γ C (p t).1 (p t).2).1
        else
          (planarVectorField S τ ρ η γ C (p t).1 (p t).2).2) =
          (planarVectorField S τ ρ η γ C (p t).1 (p t).2).1 := by
      simp [hle]
    exact hcoeff.symm ▸ hmin
  · by_cases hgt : (p t).2 < (p t).1
    · have hcont := hfst.continuousAt.sub hsnd.continuousAt
      have hevent : ∀ᶠ u in 𝓝 t, (p u).2 < (p u).1 :=
      (hcont.eventually (Ioi_mem_nhds (sub_pos.mpr hgt))).mono
        (fun _ hu => sub_pos.mp hu)
      have hEq : (fun u => min (p u).1 (p u).2) =ᶠ[𝓝 t]
          (fun u => (p u).2) := by
        filter_upwards [hevent] with u hu
        exact min_eq_right hu.le
      have hmin := hsnd.congr_of_eventuallyEq hEq
      have hnot : ¬ (p t).1 ≤ (p t).2 := not_le_of_gt hgt
      simpa [if_neg hnot] using hmin
    · have heq : (p t).1 = (p t).2 := by
        rcases lt_or_eq_of_le (le_of_not_gt hlt) with h | h
        · exact (hgt h).elim
        · exact h.symm
      have hdiag :
          (planarVectorField S τ ρ η γ C (p t).1 (p t).2).1 =
            (planarVectorField S τ ρ η γ C (p t).1 (p t).2).2 := by
        rw [heq]
        exact planarVectorField_coordinates_equal_on_diagonal S τ ρ η γ C _
      have hmin := hasDerivAt_min_of_eq_deriv
        (fun u => (p u).1) (fun u => (p u).2) t
        (planarVectorField S τ ρ η γ C (p t).1 (p t).2).1
        hfst (hdiag ▸ hsnd) heq
      have hle : (p t).1 ≤ (p t).2 := by rw [heq]
      have hcoeff :
          (if (p t).1 ≤ (p t).2 then
            (planarVectorField S τ ρ η γ C (p t).1 (p t).2).1
          else
            (planarVectorField S τ ρ η γ C (p t).1 (p t).2).2) =
            (planarVectorField S τ ρ η γ C (p t).1 (p t).2).1 := by
        simp [hle]
      exact hcoeff.symm ▸ hmin

set_option maxHeartbeats 600000

/-- Under the actual comparison inequality, the weighted incentive of the
smaller coordinate is nonnegative at the perturbed ghost value. -/
theorem modelIncentive_weighted_min_nonneg
    (τ ρ η γ m₀ zbar m₁ eps m M : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (heps : 0 ≤ eps)
    (hm₀m : m₀ ≤ m) (hm : 0 < m) (hmM : m ≤ M) (hM1 : M ≤ 1) :
    0 ≤ m * modelIncentive τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) m M := by
  have hMpos : 0 < M := lt_of_lt_of_le hm hmM
  have hprodNonneg : 0 ≤ m * M := mul_nonneg hm.le hMpos.le
  have hmLe1 : m ≤ 1 := hmM.trans hM1
  have hprodLe : m * M ≤ 1 := by
    calc
      m * M ≤ 1 * M := mul_le_mul_of_nonneg_right hmLe1 hMpos.le
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hM1 (by norm_num)
      _ = 1 := by ring
  have hzlo : m₀ ≤ Real.sqrt (m * M) := by
    apply le_trans hm₀m
    apply (Real.le_sqrt hm.le hprodNonneg).2
    nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hmM)]
  have hzhi : Real.sqrt (m * M) ≤ 1 :=
    Real.sqrt_le_one.mpr hprodLe
  have hgap : 0 ≤ Rtau τ ρ η γ zbar -
      Rtau τ ρ η γ (Real.sqrt (m * M)) := by
    by_cases hz : Real.sqrt (m * M) = zbar
    · rw [hz]
      simp
    · exact sub_nonneg.mpr
        (hghost.strict_max (Real.sqrt (m * M)) hzlo hzhi hz).le
  have hGamma : 0 < Gamma ρ γ (Real.sqrt (m * M)) := by
    unfold Gamma
    exact mul_pos (mul_pos hγ (Real.rpow_pos_of_pos hρ γ))
      (Real.rpow_pos_of_pos (Real.sqrt_pos.2 (mul_pos hm hMpos)) _)
  have hdirection : 0 ≤ diagonalDirection τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) (Real.sqrt (m * M)) := by
    rw [diagonalDirection_perturbation]
    unfold diagonalDirection
    exact add_nonneg
      (mul_nonneg hGamma.le hgap)
      (mul_nonneg heps hGamma.le)
  by_cases hmM_eq : m = M
  · subst M
    have hz : Real.sqrt (m * m) = m := by
      rw [show m * m = m ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_nonneg hm.le]
    have hdiag := modelIncentive_diagonal_direction τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) m hρ hm
    rw [hz] at hdirection
    simpa [hdiag] using hdirection
  · have hmLtM : m < M := lt_of_le_of_ne hmM hmM_eq
    have hcmp := modelComparisonDelta_ge_integral τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) m M
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hm hmLtM hM1
    have hdelta : 0 ≤
        m * modelIncentive τ ρ η γ
          (Rtau τ ρ η γ zbar + eps) m M -
          diagonalDirection τ ρ η γ (Rtau τ ρ η γ zbar + eps)
            (Real.sqrt (m * M)) :=
      le_trans hcmp.2.le hcmp.1
    linarith

/-- The active component of the manuscript's planar vector field points
nonnegatively along the smaller coordinate, including on the diagonal. -/
theorem planarVectorField_min_component_nonneg
    (S τ ρ η γ m₀ zbar m₁ eps x y : ℝ)
    (hS : 0 ≤ S)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (heps : 0 ≤ eps)
    (hx : m₀ ≤ x) (hx1 : x ≤ 1)
    (hy : m₀ ≤ y) (hy1 : y ≤ 1) :
    0 ≤ if x ≤ y then
      (planarVectorField S τ ρ η γ (Rtau τ ρ η γ zbar + eps) x y).1
    else
      (planarVectorField S τ ρ η γ (Rtau τ ρ η γ zbar + eps) x y).2 := by
  by_cases hxy : x ≤ y
  · have hweighted := modelIncentive_weighted_min_nonneg
      τ ρ η γ m₀ zbar m₁ eps x y hτ hτ1 hρ hρ1 hη hη1 hγ hγ1
      hghost heps hx (lt_of_lt_of_le hghost.m₀_pos hx) hxy hy1
    have hpref : 0 ≤ S * x * (1 - x) ^ 2 :=
      mul_nonneg (mul_nonneg hS (le_trans hghost.m₀_pos.le hx)) (sq_nonneg _)
    rw [if_pos hxy, planarVectorField_fst]
    calc
      0 ≤ S * x * (1 - x) ^ 2 *
          (x * modelIncentive τ ρ η γ
            (Rtau τ ρ η γ zbar + eps) x y) :=
        mul_nonneg hpref hweighted
      _ = S * x ^ 2 * (1 - x) ^ 2 *
          modelIncentive τ ρ η γ
            (Rtau τ ρ η γ zbar + eps) x y := by ring
  · have hyx : y < x := lt_of_not_ge hxy
    have hweighted := modelIncentive_weighted_min_nonneg
      τ ρ η γ m₀ zbar m₁ eps y x hτ hτ1 hρ hρ1 hη hη1 hγ hγ1
      hghost heps hy (lt_of_lt_of_le hghost.m₀_pos hy) hyx.le hx1
    have hpref : 0 ≤ S * y * (1 - y) ^ 2 :=
      mul_nonneg (mul_nonneg hS (le_trans hghost.m₀_pos.le hy)) (sq_nonneg _)
    rw [if_neg hxy, planarVectorField_snd]
    calc
      0 ≤ S * y * (1 - y) ^ 2 *
          (y * modelIncentive τ ρ η γ
            (Rtau τ ρ η γ zbar + eps) y x) :=
        mul_nonneg hpref hweighted
      _ = S * y ^ 2 * (1 - y) ^ 2 *
          modelIncentive τ ρ η γ
            (Rtau τ ρ η γ zbar + eps) y x := by ring

/-- The minimum path's actual derivative is nonnegative at every time in
the interval, derived from the exact planar equation and the simple-ghost
comparison. This also covers ties via `planarODEOn_min_hasDerivAt`. -/
theorem planarODEOn_min_deriv_nonneg
    (S τ ρ η γ m₀ zbar m₁ eps a b : ℝ) (p : ℝ → ℝ × ℝ) (t : ℝ)
    (hS : 0 < S)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (heps : 0 ≤ eps)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) p a b)
    (ht : t ∈ Icc a b)
    (hstate : m₀ ≤ (p t).1 ∧ (p t).1 ≤ 1 ∧
      m₀ ≤ (p t).2 ∧ (p t).2 ≤ 1) :
    0 ≤ deriv (fun u => min (p u).1 (p u).2) t := by
  have hmin := planarODEOn_min_hasDerivAt S τ ρ η γ
    (Rtau τ ρ η γ zbar + eps) p a b t htraj ht
  rw [hmin.deriv]
  exact planarVectorField_min_component_nonneg S τ ρ η γ m₀ zbar m₁ eps
    (p t).1 (p t).2 hS.le hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost heps
    hstate.1 hstate.2.1 hstate.2.2.1 hstate.2.2.2

/-- The actual minimum coordinate is nondecreasing on every time interval
where the solution remains in the manuscript's admissible state region. -/
theorem planarODEOn_min_monotoneOn
    (S τ ρ η γ m₀ zbar m₁ eps a b : ℝ) (p : ℝ → ℝ × ℝ)
    (hS : 0 < S)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (heps : 0 ≤ eps)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) p a b)
    (hstate : ∀ t ∈ Icc a b,
      m₀ ≤ (p t).1 ∧ (p t).1 ≤ 1 ∧
        m₀ ≤ (p t).2 ∧ (p t).2 ≤ 1) :
    MonotoneOn (fun t => min (p t).1 (p t).2) (Icc a b) := by
  let mpath := fun t => min (p t).1 (p t).2
  have hcont : ContinuousOn mpath (Icc a b) := by
    intro t ht
    exact (planarODEOn_min_hasDerivAt S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) p a b t htraj ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ mpath (interior (Icc a b)) := by
    intro t ht
    have ht' : t ∈ Icc a b := interior_subset ht
    exact (planarODEOn_min_hasDerivAt S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) p a b t htraj ht').differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ interior (Icc a b), 0 ≤ deriv mpath t := by
    intro t ht
    have ht' : t ∈ Icc a b := interior_subset ht
    exact planarODEOn_min_deriv_nonneg S τ ρ η γ m₀ zbar m₁ eps a b p t
      hS hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost heps htraj ht'
      (hstate t ht')
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff hderiv

/-- Uniform lower bound for the actual comparison integrand, using the
power-weighting estimate `L(q) ≥ γ²` valid on the full probability interval. -/
theorem comparisonPathLIntegrand_ge_gamma_sq
    (τ η γ ρ z σ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hx : 0 < comparisonPathX z σ)
    (hx1 : comparisonPathX z σ < 1)
    (hy : 0 < comparisonPathY z σ)
    (hy1 : comparisonPathY z σ ≤ 1) :
    comparisonPathX z σ * (1 - τ * η) * γ ^ 2 ≤
      comparisonPathLIntegrand τ η γ ρ z σ := by
  have hq1 := Q1_unit_interval ρ η
    (comparisonPathX z σ) (comparisonPathY z σ)
    hρ.le hρ1 hη hη1 hx.le hx1.le hy.le hy1
  have hq2 := Q2_unit_interval ρ η
    (comparisonPathX z σ) (comparisonPathY z σ)
    hρ.le hρ1 hη hη1 hx.le hx1.le hy.le hy1
  have hq3 := Q3_unit_interval ρ η
    (comparisonPathX z σ) (comparisonPathY z σ)
    hρ.le hρ1 hx.le hx1.le hy.le hy1
  have hq1pos := Q1_pos_y_le_one ρ η
    (comparisonPathX z σ) (comparisonPathY z σ)
    hρ hη hx hx1 hy hy1
  have hq2pos := Q2_pos_y_le_one ρ η
    (comparisonPathX z σ) (comparisonPathY z σ)
    hρ hη hx hx1 hy hy1
  have hq3pos := Q3_pos_y_le_one ρ η
    (comparisonPathX z σ) (comparisonPathY z σ)
    hρ hx hx1 hy hy1
  have hL1 := powerWeightL_lower_bound γ
    (Q1 ρ η (comparisonPathX z σ) (comparisonPathY z σ)) 1
    hγ hγ1 hq1pos (by norm_num) hq1.2 (by norm_num)
  have hL2 := powerWeightL_lower_bound γ
    (Q2 ρ η (comparisonPathX z σ) (comparisonPathY z σ)) 1
    hγ hγ1 hq2pos (by norm_num) hq2.2 (by norm_num)
  have hL3 := powerWeightL_lower_bound γ
    (Q3 ρ η (comparisonPathX z σ) (comparisonPathY z σ)) 1
    hγ hγ1 hq3pos (by norm_num) hq3.2 (by norm_num)
  have hL : γ ^ 2 ≤ min
      (powerWeightL γ (Q1 ρ η (comparisonPathX z σ) (comparisonPathY z σ)))
      (min
        (powerWeightL γ (Q2 ρ η (comparisonPathX z σ) (comparisonPathY z σ)))
        (powerWeightL γ (Q3 ρ η (comparisonPathX z σ) (comparisonPathY z σ)))) := by
    apply le_min
    · simpa using hL1.1
    · apply le_min
      · simpa using hL2.1
      · simpa using hL3.1
  have hcoef : 0 ≤ comparisonPathX z σ * (1 - τ * η) := by
    have hτη : τ * η ≤ 1 / 2 := by
      calc
        τ * η ≤ τ * 1 := mul_le_mul_of_nonneg_left hη1 hτ
        _ = τ := by ring
        _ ≤ 1 / 2 := hτ1
    exact mul_nonneg hx.le (by linarith)
  unfold comparisonPathLIntegrand
  exact mul_le_mul_of_nonneg_left hL hcoef

/-- Quantitative comparison along the full manuscript path implies a
strictly positive linear asymmetry contribution. The uniform coefficient
is derived from the exact power-weighted integrand, not assumed. -/
theorem modelComparisonDelta_ge_uniform_linear
    (τ ρ η γ C x y : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hx : 0 < x) (hxy : x < y) (hy1 : y ≤ 1) :
    x * modelIncentive τ ρ η γ C x y -
        diagonalDirection τ ρ η γ C (Real.sqrt (x * y)) ≥
      x * (1 - τ * η) * γ ^ 2 * (Real.log (y / x) / 2) := by
  let z := Real.sqrt (x * y)
  let s := Real.log (y / x) / 2
  have hy : 0 < y := lt_trans hx hxy
  have hs : 0 < s := by
    dsimp [s]
    have hratio : 1 < y / x := (one_lt_div hx).2 hxy
    exact div_pos (Real.log_pos hratio) (by norm_num)
  have hz : 0 < z := Real.sqrt_pos.2 (mul_pos hx hy)
  have hz_y : z < y := by
    dsimp [z]
    apply (Real.sqrt_lt (mul_nonneg hx.le hy.le) hy.le).2
    nlinarith [mul_pos (sub_pos.mpr hxy) hy]
  have hEndpoints := comparisonPath_endpoints_of_positive_pair x y hx hy
  have hpath : ∀ u ∈ Icc (0 : ℝ) s,
      0 < comparisonPathX z u ∧
        comparisonPathX z u < 1 ∧
          0 < comparisonPathY z u ∧ comparisonPathY z u ≤ 1 := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hus : u ≤ s := hu.2
    have hXpos : 0 < comparisonPathX z u := by
      unfold comparisonPathX
      exact mul_pos hz (Real.exp_pos _)
    have hYpos : 0 < comparisonPathY z u := by
      unfold comparisonPathY
      exact mul_pos hz (Real.exp_pos _)
    have hExpX : Real.exp (-u) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hXleZ : comparisonPathX z u ≤ z := by
      unfold comparisonPathX
      simpa using mul_le_mul_of_nonneg_left hExpX hz.le
    have hXlt : comparisonPathX z u < 1 :=
      lt_of_le_of_lt hXleZ (hz_y.trans_le hy1)
    have hExpY : Real.exp u ≤ Real.exp s :=
      Real.exp_le_exp.mpr hus
    have hYle : comparisonPathY z u ≤ y := by
      rw [← hEndpoints.2]
      unfold comparisonPathY
      exact mul_le_mul_of_nonneg_left hExpY hz.le
    exact ⟨hXpos, hXlt, hYpos, hYle.trans hy1⟩
  have hcore := modelComparisonDelta_ge_integral τ ρ η γ C x y
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hx hxy hy1
  have hpathCore := modelComparisonDeltaOnPath_ge_integral
    τ ρ η γ C z s hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hs.le hpath
  have hIntLower : ∫ u in (0 : ℝ)..s,
      comparisonPathLIntegrand τ η γ ρ z u ≥
        x * (1 - τ * η) * γ ^ 2 * s := by
    have hpoint : ∀ u ∈ Icc (0 : ℝ) s,
        x * (1 - τ * η) * γ ^ 2 ≤
          comparisonPathLIntegrand τ η γ ρ z u := by
      intro u hu
      have hpathu := hpath u hu
      have hXlower : x ≤ comparisonPathX z u := by
        calc
          x = comparisonPathX z s := hEndpoints.1.symm
          _ ≤ comparisonPathX z u := by
            unfold comparisonPathX
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith [hu.2])) hz.le
      have hbound := comparisonPathLIntegrand_ge_gamma_sq τ η γ ρ z u
        hτ hτ1 hρ hρ1 hη hη1 hγ hγ1
        hpathu.1 hpathu.2.1 hpathu.2.2.1 hpathu.2.2.2
      have hcoef : 0 ≤ (1 - τ * η) * γ ^ 2 := by
        have hτη : τ * η ≤ 1 / 2 := by
          calc
            τ * η ≤ τ * 1 := mul_le_mul_of_nonneg_left hη1 hτ
            _ = τ := by ring
            _ ≤ 1 / 2 := hτ1
        exact mul_nonneg (by linarith) (sq_nonneg γ)
      calc
        x * (1 - τ * η) * γ ^ 2 =
            x * ((1 - τ * η) * γ ^ 2) := by ring
        _ ≤ comparisonPathX z u * ((1 - τ * η) * γ ^ 2) :=
          mul_le_mul_of_nonneg_right hXlower hcoef
        _ = comparisonPathX z u * (1 - τ * η) * γ ^ 2 := by ring
        _ ≤ comparisonPathLIntegrand τ η γ ρ z u := hbound
    have hconst : IntervalIntegrable
        (fun _ : ℝ => x * (1 - τ * η) * γ ^ 2)
        MeasureTheory.volume 0 s := intervalIntegrable_const
    have hInt := intervalIntegral.integral_mono_on hs.le
      hconst hpathCore.2 hpoint
    calc
      x * (1 - τ * η) * γ ^ 2 * s =
          ∫ u in (0 : ℝ)..s, (fun _ : ℝ => x * (1 - τ * η) * γ ^ 2) u := by
            simp [intervalIntegral.integral_const, smul_eq_mul]
            ring
      _ ≤ ∫ u in (0 : ℝ)..s, comparisonPathLIntegrand τ η γ ρ z u := hInt
  exact hIntLower.trans hcore.1

/-- The exact planar field is continuous on the admissible compact
probability box. Positivity of the three primitive probabilities justifies
the real powers in the actual incentive function. -/
theorem planarVectorField_continuousOn_probabilityBox
    (S τ ρ η γ C m₀ : ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hm₀ : 0 < m₀) (hm₀1 : m₀ ≤ 1) :
    ContinuousOn
      (fun p : ℝ × ℝ => planarVectorField S τ ρ η γ C p.1 p.2)
      (Icc m₀ 1 ×ˢ Icc m₀ 1) := by
  let box : Set (ℝ × ℝ) := Icc m₀ 1 ×ˢ Icc m₀ 1
  have hx : ContinuousOn (fun p : ℝ × ℝ => p.1) box := by
    dsimp [box]
    exact continuousOn_fst
  have hy : ContinuousOn (fun p : ℝ × ℝ => p.2) box := by
    dsimp [box]
    exact continuousOn_snd
  have hq1cont : ContinuousOn (fun p : ℝ × ℝ => Q1 ρ η p.1 p.2) box := by
    dsimp [box]
    fun_prop [Q1]
  have hq2cont : ContinuousOn (fun p : ℝ × ℝ => Q2 ρ η p.1 p.2) box := by
    dsimp [box]
    fun_prop [Q2]
  have hq3cont : ContinuousOn (fun p : ℝ × ℝ => Q3 ρ η p.1 p.2) box := by
    dsimp [box]
    fun_prop [Q3]
  have hq1pos : ∀ p ∈ box, 0 < Q1 ρ η p.1 p.2 := by
    intro p hp
    change p.1 ∈ Icc m₀ 1 ∧ p.2 ∈ Icc m₀ 1 at hp
    have hx0 : 0 < p.1 := lt_of_lt_of_le hm₀ hp.1.1
    have hy0 : 0 < p.2 := lt_of_lt_of_le hm₀ hp.2.1
    have hxcomp : 0 ≤ 1 - p.1 := sub_nonneg.mpr hp.1.2
    have hycomp : 0 ≤ 1 - p.2 := sub_nonneg.mpr hp.2.2
    have hbase : 0 < ρ * p.1 * p.2 := by positivity
    unfold Q1
    nlinarith [mul_nonneg (mul_nonneg hxcomp hycomp) hη,
      mul_nonneg (mul_nonneg hη hxcomp) hy0.le,
      mul_nonneg (mul_nonneg hη hx0.le) hycomp, hbase]
  have hq2pos : ∀ p ∈ box, 0 < Q2 ρ η p.1 p.2 := by
    intro p hp
    change p.1 ∈ Icc m₀ 1 ∧ p.2 ∈ Icc m₀ 1 at hp
    have hx0 : 0 < p.1 := lt_of_lt_of_le hm₀ hp.1.1
    have hy0 : 0 < p.2 := lt_of_lt_of_le hm₀ hp.2.1
    have hxcomp : 0 ≤ 1 - p.1 := sub_nonneg.mpr hp.1.2
    have hycomp : 0 ≤ 1 - p.2 := sub_nonneg.mpr hp.2.2
    have hbase : 0 < ρ * p.1 * p.2 := by positivity
    unfold Q2
    nlinarith [mul_nonneg (mul_nonneg hxcomp hycomp) hη,
      mul_nonneg (mul_nonneg hη hxcomp) hy0.le, hbase]
  have hq3pos : ∀ p ∈ box, 0 < Q3 ρ η p.1 p.2 := by
    intro p hp
    change p.1 ∈ Icc m₀ 1 ∧ p.2 ∈ Icc m₀ 1 at hp
    have hx0 : 0 < p.1 := lt_of_lt_of_le hm₀ hp.1.1
    have hy0 : 0 < p.2 := lt_of_lt_of_le hm₀ hp.2.1
    have hxcomp : 0 ≤ 1 - p.1 := sub_nonneg.mpr hp.1.2
    have hycomp : 0 ≤ 1 - p.2 := sub_nonneg.mpr hp.2.2
    have hbase : 0 < ρ * p.1 * p.2 := by positivity
    unfold Q3
    nlinarith [mul_nonneg hxcomp hycomp, hbase]
  have hq1pow : ContinuousOn
      (fun p : ℝ × ℝ => Real.rpow (Q1 ρ η p.1 p.2) (γ - 1)) box :=
    hq1cont.rpow_const (fun p hp => Or.inl (hq1pos p hp).ne')
  have hq2pow : ContinuousOn
      (fun p : ℝ × ℝ => Real.rpow (Q2 ρ η p.1 p.2) (γ - 1)) box :=
    hq2cont.rpow_const (fun p hp => Or.inl (hq2pos p hp).ne')
  have hq3pow : ContinuousOn
      (fun p : ℝ × ℝ => Real.rpow (Q3 ρ η p.1 p.2) (γ - 1)) box :=
    hq3cont.rpow_const (fun p hp => Or.inl (hq3pos p hp).ne')
  have hxy : ContinuousOn (fun p : ℝ × ℝ => p.1 * p.2) box := hx.mul hy
  have hxypos : ∀ p ∈ box, 0 < p.1 * p.2 := by
    intro p hp
    change p.1 ∈ Icc m₀ 1 ∧ p.2 ∈ Icc m₀ 1 at hp
    exact mul_pos (lt_of_lt_of_le hm₀ hp.1.1) (lt_of_lt_of_le hm₀ hp.2.1)
  have hxyPow : ContinuousOn
      (fun p : ℝ × ℝ => Real.rpow (p.1 * p.2) (γ - 1)) box :=
    hxy.rpow_const (fun p hp => Or.inl (hxypos p hp).ne')
  have hconstRisk : ContinuousOn
      (fun _ : ℝ × ℝ => C * γ * Real.rpow ρ γ) box := continuousOn_const
  have hslope : ContinuousOn
      (fun p : ℝ × ℝ => modelPayoffSlope τ ρ η γ p.1 p.2) box := by
    unfold modelPayoffSlope
    fun_prop [dQ1Own, dQ2Own, dQ3Own]
  have hmodel : ContinuousOn
      (fun p : ℝ × ℝ => modelIncentive τ ρ η γ C p.1 p.2) box := by
    change ContinuousOn
      (fun p : ℝ × ℝ =>
        γ * modelPayoffSlope τ ρ η γ p.1 p.2 +
          C * γ * Real.rpow ρ γ * Real.rpow (p.1 * p.2) (γ - 1) * p.2) box
    exact (continuousOn_const.mul hslope).add
      ((hconstRisk.mul hxyPow).mul hy)
  have hswap : ContinuousOn (fun p : ℝ × ℝ => (p.2, p.1)) box := by
    fun_prop
  have hmem : ∀ p ∈ box, (p.2, p.1) ∈ box := by
    intro p hp
    simp only [box, Set.mem_prod, mem_Icc] at hp ⊢
    rcases hp with ⟨⟨hlo₁, hhi₁⟩, ⟨hlo₂, hhi₂⟩⟩
    exact ⟨⟨hlo₂, hhi₂⟩, ⟨hlo₁, hhi₁⟩⟩
  have hslopeSwap : ContinuousOn
      (fun p : ℝ × ℝ => modelPayoffSlope τ ρ η γ p.2 p.1) box := by
    simpa [Function.comp_def] using hslope.comp hswap hmem
  have hxyPowSwap : ContinuousOn
      (fun p : ℝ × ℝ => Real.rpow (p.2 * p.1) (γ - 1)) box := by
    simpa [Function.comp_def] using hxyPow.comp hswap hmem
  have hmodelSwap : ContinuousOn
      (fun p : ℝ × ℝ => modelIncentive τ ρ η γ C p.2 p.1) box := by
    change ContinuousOn
      (fun p : ℝ × ℝ =>
        γ * modelPayoffSlope τ ρ η γ p.2 p.1 +
          C * γ * Real.rpow ρ γ * Real.rpow (p.2 * p.1) (γ - 1) * p.1) box
    exact (continuousOn_const.mul hslopeSwap).add
      ((hconstRisk.mul hxyPowSwap).mul hx)
  have hleftPref : ContinuousOn
      (fun p : ℝ × ℝ => S * p.1 ^ 2 * (1 - p.1) ^ 2) box := by
    fun_prop
  have hrightPref : ContinuousOn
      (fun p : ℝ × ℝ => S * p.2 ^ 2 * (1 - p.2) ^ 2) box := by
    fun_prop
  have hleft := hleftPref.mul hmodel
  have hright := hrightPref.mul hmodelSwap
  change ContinuousOn
    (fun p : ℝ × ℝ =>
      (S * p.1 ^ 2 * (1 - p.1) ^ 2 * modelIncentive τ ρ η γ C p.1 p.2,
       S * p.2 ^ 2 * (1 - p.2) ^ 2 * modelIncentive τ ρ η γ C p.2 p.1)) box
  exact hleft.prodMk hright

set_option maxHeartbeats 200000

/-- Every coordinate of an actual planar solution is absolutely continuous
on its time interval, provided the solution remains in the admissible
probability box. The derivative bound is obtained from continuity of the
actual vector field on that compact box. -/
theorem planarODEOn_fst_absolutelyContinuous
    (S τ ρ η γ C m₀ a b : ℝ) (p : ℝ → ℝ × ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hm₀ : 0 < m₀) (hm₀1 : m₀ ≤ 1)
    (hab : a ≤ b)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ C p a b)
    (hbox : ∀ t ∈ Icc a b, p t ∈ Icc m₀ 1 ×ˢ Icc m₀ 1) :
    AbsolutelyContinuousOnInterval (fun t => (p t).1) a b := by
  let box : Set (ℝ × ℝ) := Icc m₀ 1 ×ˢ Icc m₀ 1
  have hcompact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hfield := planarVectorField_continuousOn_probabilityBox
    S τ ρ η γ C m₀ hρ hη hm₀ hm₀1
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ q ∈ box,
      ‖planarVectorField S τ ρ η γ C q.1 q.2‖ ≤ B :=
    hcompact.exists_bound_of_continuousOn hfield
  have hBnonneg : 0 ≤ B := by
    have hpoint : (m₀, m₀) ∈ box := by
      simp only [box, Set.mem_prod, mem_Icc]
      exact ⟨⟨le_rfl, hm₀1⟩, ⟨le_rfl, hm₀1⟩⟩
    have := hB (m₀, m₀) hpoint
    exact le_trans (norm_nonneg _) this
  let Bnn : NNReal := ⟨B, hBnonneg⟩
  have hderivBound (t : ℝ) (ht : t ∈ Icc a b) :
      ‖deriv (fun u => (p u).1) t‖ ≤ B := by
    rw [(planarODEOn_fst_hasDerivAt S τ ρ η γ C p a b t htraj ht).deriv]
    exact (norm_fst_le _).trans (hB (p t) (hbox t ht))
  have hdiff : ∀ t ∈ uIcc a b, DifferentiableAt ℝ (fun u => (p u).1) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (planarODEOn_fst_hasDerivAt S τ ρ η γ C p a b t htraj ht).differentiableAt
  have hbound : ∀ t ∈ uIcc a b,
      ‖deriv (fun u => (p u).1) t‖₊ ≤ Bnn := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hreal :
        (‖deriv (fun u => (p u).1) t‖₊ : ℝ) ≤ (Bnn : ℝ) := by
      rw [coe_nnNorm]
      change ‖deriv (fun u => (p u).1) t‖ ≤ B
      exact hderivBound t ht
    exact NNReal.coe_le_coe.mp hreal
  have hlip : LipschitzOnWith Bnn (fun t => (p t).1) (uIcc a b) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le hdiff hbound (convex_uIcc a b)
  exact hlip.absolutelyContinuousOnInterval

theorem planarODEOn_snd_absolutelyContinuous
    (S τ ρ η γ C m₀ a b : ℝ) (p : ℝ → ℝ × ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hm₀ : 0 < m₀) (hm₀1 : m₀ ≤ 1)
    (hab : a ≤ b)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ C p a b)
    (hbox : ∀ t ∈ Icc a b, p t ∈ Icc m₀ 1 ×ˢ Icc m₀ 1) :
    AbsolutelyContinuousOnInterval (fun t => (p t).2) a b := by
  let box : Set (ℝ × ℝ) := Icc m₀ 1 ×ˢ Icc m₀ 1
  have hcompact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hfield := planarVectorField_continuousOn_probabilityBox
    S τ ρ η γ C m₀ hρ hη hm₀ hm₀1
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ q ∈ box,
      ‖planarVectorField S τ ρ η γ C q.1 q.2‖ ≤ B :=
    hcompact.exists_bound_of_continuousOn hfield
  have hBnonneg : 0 ≤ B := by
    have hpoint : (m₀, m₀) ∈ box := by
      simp only [box, Set.mem_prod, mem_Icc]
      exact ⟨⟨le_rfl, hm₀1⟩, ⟨le_rfl, hm₀1⟩⟩
    have := hB (m₀, m₀) hpoint
    exact le_trans (norm_nonneg _) this
  let Bnn : NNReal := ⟨B, hBnonneg⟩
  have hderivBound (t : ℝ) (ht : t ∈ Icc a b) :
      ‖deriv (fun u => (p u).2) t‖ ≤ B := by
    rw [(planarODEOn_snd_hasDerivAt S τ ρ η γ C p a b t htraj ht).deriv]
    exact (norm_snd_le _).trans (hB (p t) (hbox t ht))
  have hdiff : ∀ t ∈ uIcc a b, DifferentiableAt ℝ (fun u => (p u).2) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (planarODEOn_snd_hasDerivAt S τ ρ η γ C p a b t htraj ht).differentiableAt
  have hbound : ∀ t ∈ uIcc a b,
      ‖deriv (fun u => (p u).2) t‖₊ ≤ Bnn := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hreal :
        (‖deriv (fun u => (p u).2) t‖₊ : ℝ) ≤ (Bnn : ℝ) := by
      rw [coe_nnNorm]
      change ‖deriv (fun u => (p u).2) t‖ ≤ B
      exact hderivBound t ht
    exact NNReal.coe_le_coe.mp hreal
  have hlip : LipschitzOnWith Bnn (fun t => (p t).2) (uIcc a b) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le hdiff hbound (convex_uIcc a b)
  exact hlip.absolutelyContinuousOnInterval

/-- The manuscript minimum path is absolutely continuous on compact time
intervals. This follows from the actual ODE and the compact invariant
probability box, and holds regardless of how often the coordinates cross. -/
theorem planarODEOn_min_absolutelyContinuous
    (S τ ρ η γ C m₀ a b : ℝ) (p : ℝ → ℝ × ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hm₀ : 0 < m₀) (hm₀1 : m₀ ≤ 1)
    (hab : a ≤ b)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ C p a b)
    (hbox : ∀ t ∈ Icc a b, p t ∈ Icc m₀ 1 ×ˢ Icc m₀ 1) :
    AbsolutelyContinuousOnInterval (fun t => min (p t).1 (p t).2) a b := by
  have hfst := planarODEOn_fst_absolutelyContinuous
    S τ ρ η γ C m₀ a b p hρ hη hm₀ hm₀1 hab htraj hbox
  have hsnd := planarODEOn_snd_absolutelyContinuous
    S τ ρ η γ C m₀ a b p hρ hη hm₀ hm₀1 hab htraj hbox
  have habs : AbsolutelyContinuousOnInterval
      (fun t => |(p t).1 - (p t).2|) a b := by
    have h := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval
      (hfst.sub hsnd)
    simpa [Function.comp_def, Real.norm_eq_abs] using h
  have hsum := hfst.add hsnd
  have hformula : (fun t => min (p t).1 (p t).2) =
      (fun t => (1 / 2 : ℝ) *
        ((p t).1 + (p t).2 - |(p t).1 - (p t).2|)) := by
    funext t
    by_cases h : (p t).1 ≤ (p t).2
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have hlt : (p t).2 < (p t).1 := lt_of_not_ge h
      rw [min_eq_right hlt.le, abs_of_pos (sub_pos.mpr hlt)]
      ring
  have hcomb := (hsum.sub habs).const_mul (1 / 2 : ℝ)
  rw [hformula]
  exact hcomb

end BasinLean

#print axioms BasinLean.bottleneck_integral_scaled
#print axioms BasinLean.deriv_Q1_first
#print axioms BasinLean.deriv_Q2_first
#print axioms BasinLean.deriv_Q3_first
#print axioms BasinLean.modelIncentive_eq_normalized_value_deriv
#print axioms BasinLean.modelIncentive_diagonal_direction
#print axioms BasinLean.modelIncentive_diagonal_value
#print axioms BasinLean.modelIncentive_diagonal_direction_under_manuscript_assumptions
#print axioms BasinLean.taylor_remainder_lagrange
#print axioms BasinLean.taylor_remainder_abs_bound
#print axioms BasinLean.taylor_remainder_signed_bounds
#print axioms BasinLean.passage_time_from_potential
#print axioms BasinLean.arctangent_window_limit
#print axioms BasinLean.scaled_bottleneck_limit
#print axioms BasinLean.local_bottleneck_constant_limit
#print axioms BasinLean.outsideSpeed_pos
#print axioms BasinLean.K0Outside_nonneg
#print axioms BasinLean.outside_time_le_K0
#print axioms BasinLean.diagonalSpeedFactor_pos
#print axioms BasinLean.diagonalSpeedFactor_le_one
#print axioms BasinLean.diagonalAplus_bounds
#print axioms BasinLean.diagonalSpeedFactor_continuousAt
#print axioms BasinLean.diagonalAplus_tendsto
#print axioms BasinLean.diagonalScalarField_eq_model_ode
#print axioms BasinLean.diagonalScalarField_eq_gap_form
#print axioms BasinLean.diagonalScalarField_pos_on_simpleGhost_interval
#print axioms BasinLean.diagonalScalarField_locally_lipschitz
#print axioms BasinLean.diagonalScalarField_le_bottleneck
#print axioms BasinLean.displacement_square
#print axioms BasinLean.cone_ratio_bound
#print axioms BasinLean.Rtau
#print axioms BasinLean.Q1Diag_pos
#print axioms BasinLean.Q2Diag_pos
#print axioms BasinLean.Q3Diag_pos
#print axioms BasinLean.Rtau_contDiffAt
#print axioms BasinLean.Rtau_contDiffOn
#print axioms BasinLean.RtauCurvatureMagnitude_continuousAt
#print axioms BasinLean.simpleGhost_Rtau_deriv_eq_zero
#print axioms BasinLean.simpleGhost_curvature_identity
#print axioms BasinLean.simpleGhost_local_concavity
#print axioms BasinLean.Rtau_curvature_coefficients_attained
#print axioms BasinLean.simpleGhost_Rtau_taylor_bounds
#print axioms BasinLean.simpleGhost_Rtau_curvature_coefficients_tendsto
#print axioms BasinLean.diagonalFlightKernel_continuous
#print axioms BasinLean.diagonalFlightTime_hasDerivAt
#print axioms BasinLean.diagonalFlightTime_strictMonoOn
#print axioms BasinLean.diagonalFlightTimeOrderIso
#print axioms BasinLean.diagonalTrajectoryOn_flightTime
#print axioms BasinLean.diagonalTrajectory_hasDerivAt
#print axioms BasinLean.diagonalTrajectory_start
#print axioms BasinLean.diagonalTrajectory_end
#print axioms BasinLean.diagonalTrajectory_crosses_every_level
#print axioms BasinLean.diagonalPassageDuration_ge_bottleneck_integral
#print axioms BasinLean.diagonalBottleneckIntegral_eq_arctan
#print axioms BasinLean.diagonalBottleneckIntegral_scaled_tendsto
#print axioms BasinLean.eventually_scaled_duration_ge_of_bottleneck
#print axioms BasinLean.diagonalPassageDuration_lower_asymptotic
#print axioms BasinLean.diagonalLowerCoefficient_tendsto
#print axioms BasinLean.diagonalPassageDuration_ge_kappa_eventually
#print axioms BasinLean.diagonalTrajectory_unique_on_passage
#print axioms BasinLean.neg_powerWeightL₂_formula
#print axioms BasinLean.powerWeightL_lower_bound
#print axioms BasinLean.Q1_cross_identity
#print axioms BasinLean.Q2_cross_identity
#print axioms BasinLean.Q3_cross_identity
#print axioms BasinLean.Q1Sharp_unit_interval
#print axioms BasinLean.Q2Sharp_unit_interval
#print axioms BasinLean.Q3Sharp_unit_interval
#print axioms BasinLean.comparison_coefficients_sum
#print axioms BasinLean.measurable_occupation_time_le_of_potential
#print axioms BasinLean.quadraticBottleneckPotential_hasDerivAt
#print axioms BasinLean.quadratic_occupation_time_bound
#print axioms BasinLean.planarODEOn_min_hasDerivAt
#print axioms BasinLean.modelIncentive_weighted_min_nonneg
#print axioms BasinLean.planarVectorField_min_component_nonneg
#print axioms BasinLean.planarODEOn_min_deriv_nonneg
#print axioms BasinLean.planarODEOn_min_monotoneOn
#print axioms BasinLean.comparisonPathLIntegrand_ge_gamma_sq
#print axioms BasinLean.modelComparisonDelta_ge_uniform_linear
#print axioms BasinLean.planarVectorField_continuousOn_probabilityBox
#print axioms BasinLean.planarODEOn_fst_absolutelyContinuous
#print axioms BasinLean.planarODEOn_snd_absolutelyContinuous
#print axioms BasinLean.planarODEOn_min_absolutelyContinuous

namespace BasinLean

/-! ### The local quadratic bottleneck estimate from Theorem 10.3 -/

/-- The exact lower diagonal prefactor in Theorem 10.3:
`min_{u ∈ [zbar - 2r, zbar + r]} u(1-u)^2 · Gamma(zbar-r)`. -/
noncomputable def diagonalAminus
    (ρ γ zbar r : ℝ) : ℝ :=
  Gamma ρ γ (zbar - r) *
    sInf ((fun u : ℝ => u * (1 - u) ^ 2) ''
      Icc (zbar - 2 * r) (zbar + r))

/-- The manuscript's geometric estimate for the minimum coordinate in
`N_r`. The identity `m = z exp(-s)` is the inverse comparison-curve endpoint
identity; `s ≤ r` and `z ≤ 1` give `|m-z| ≤ s`. -/
theorem insideNeighborhood_minimum_geometry
    (m z zbar s r : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hs : 0 ≤ s) (hsr : s ≤ r)
    (hzbar : |z - zbar| ≤ r)
    (hm : m = z * Real.exp (-s)) :
    |m - z| ≤ s ∧
      (m - zbar) ^ 2 ≤ (z - zbar) ^ 2 + 3 * r * s := by
  have hexp_le : Real.exp (-s) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmz : m ≤ z := by
    rw [hm]
    calc
      z * Real.exp (-s) ≤ z * 1 :=
        mul_le_mul_of_nonneg_left hexp_le hz
      _ = z := by ring
  have hexp_lower : 1 - s ≤ Real.exp (-s) := by
    have h := Real.add_one_le_exp (-s)
    linarith
  have hdiff : z - m ≤ z * s := by
    rw [hm]
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hexp_le)]
  have hdiff_abs : |m - z| ≤ s := by
    rw [abs_of_nonpos (sub_nonpos.mpr hmz)]
    have hzs : z * s ≤ s :=
      calc
        z * s ≤ 1 * s := mul_le_mul_of_nonneg_right hz1 hs
        _ = s := by ring
    nlinarith [hdiff, hzs]
  have htriangle : |m - zbar| ≤ |z - zbar| + |m - z| := by
    calc
      |m - zbar| = |(m - z) + (z - zbar)| := by congr 1 <;> ring
      _ ≤ |m - z| + |z - zbar| := abs_add_le _ _
      _ = |z - zbar| + |m - z| := add_comm _ _
  have hbase : |m - zbar| ≤ |z - zbar| + s :=
    htriangle.trans (by nlinarith [hdiff_abs])
  have hcross :
      |z - zbar| * s ≤ r * s :=
    mul_le_mul_of_nonneg_right hzbar hs
  have hsquare : s ^ 2 ≤ r * s := by
    calc
      s ^ 2 = s * s := by ring
      _ ≤ r * s := mul_le_mul_of_nonneg_right hsr hs
  have hsqbound :
      (|z - zbar| + s) ^ 2 ≤
        (z - zbar) ^ 2 + 3 * r * s := by
    rw [add_sq, sq_abs]
    nlinarith [hcross, hsquare, hzbar]
  have hsqmono :
      |m - zbar| ^ 2 ≤ (|z - zbar| + s) ^ 2 := by
    have hmul₁ := mul_le_mul_of_nonneg_left hbase (abs_nonneg (m - zbar))
    have hmul₂ := mul_le_mul_of_nonneg_right hbase
      (show 0 ≤ |z - zbar| + s by positivity)
    nlinarith
  refine ⟨hdiff_abs, ?_⟩
  calc
    (m - zbar) ^ 2 = |m - zbar| ^ 2 := (sq_abs _).symm
    _ ≤ (|z - zbar| + s) ^ 2 := hsqmono
    _ ≤ (z - zbar) ^ 2 + 3 * r * s := hsqbound

/-- On the manuscript's minimum-coordinate interval, the exact `A_r^-`
constant bounds the product of the state prefactor and `Gamma(zbar-r)`. -/
theorem diagonalAminus_le_minimum_prefactor
    (ρ γ zbar r m : ℝ)
    (hGamma : 0 ≤ Gamma ρ γ (zbar - r))
    (hmlo : zbar - 2 * r ≤ m)
    (hmhi : m ≤ zbar + r)
    :
    diagonalAminus ρ γ zbar r ≤
      m * (1 - m) ^ 2 * Gamma ρ γ (zbar - r) := by
  let f : ℝ → ℝ := fun u => u * (1 - u) ^ 2
  let values := f '' Icc (zbar - 2 * r) (zbar + r)
  have hvalues : values.Nonempty := by
    refine ⟨f m, ?_⟩
    exact ⟨m, ⟨hmlo, hmhi⟩, rfl⟩
  have hcont : ContinuousOn f (Icc (zbar - 2 * r) (zbar + r)) := by
    dsimp [f]
    fun_prop
  have hbelow : BddBelow values :=
    isCompact_Icc.bddBelow_image hcont
  have hinf : sInf values ≤ f m := csInf_le hbelow ⟨m, ⟨hmlo, hmhi⟩, rfl⟩
  calc
    diagonalAminus ρ γ zbar r =
        Gamma ρ γ (zbar - r) * sInf values := by
          rfl
    _ ≤ Gamma ρ γ (zbar - r) * f m :=
      mul_le_mul_of_nonneg_left hinf hGamma
    _ = m * (1 - m) ^ 2 * Gamma ρ γ (zbar - r) := by
      dsimp [f]
      ring

/-- The exact absorption step in the manuscript. The `3rs` geometric error
is absorbed using `3r0 Gamma(1) Bhat ≤ cDelta`, leaving the lower diagonal
coefficient `Gamma(zbar-r)` on both terms. -/
theorem insideNeighborhood_absorption
    (m z zbar s r r₀ eps bminus Bhat cDelta GammaZ GammaLo GammaOne : ℝ)
    (hgeom : (m - zbar) ^ 2 ≤ (z - zbar) ^ 2 + 3 * r * s)
    (heps : 0 ≤ eps) (hb : 0 ≤ bminus) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hr₀ : 0 ≤ r₀) (hrr₀ : r ≤ r₀)
    (hGammaLo : 0 ≤ GammaLo) (hGamma : GammaLo ≤ GammaZ)
    (hGammaUpper : GammaZ ≤ GammaOne)
    (hBhat : bminus ≤ Bhat) (hBhat0 : 0 ≤ Bhat)
    (hAbsorb : 3 * r₀ * GammaOne * Bhat ≤ cDelta) :
    GammaZ * (eps + bminus * (z - zbar) ^ 2) + cDelta * s ≥
      GammaLo * (eps + bminus * (m - zbar) ^ 2) := by
  have hRprod : 3 * r * GammaZ * bminus ≤ cDelta := by
    have hGammaZ0 : 0 ≤ GammaZ := hGammaLo.trans hGamma
    have hGammaOne0 : 0 ≤ GammaOne :=
      le_trans hGammaLo (le_trans hGamma hGammaUpper)
    have hrg : 3 * r * GammaZ ≤ 3 * r₀ * GammaOne := by
      calc
        3 * r * GammaZ = 3 * (r * GammaZ) := by ring
        _ ≤ 3 * (r₀ * GammaZ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrr₀ hGammaZ0) (by norm_num)
        _ ≤ 3 * (r₀ * GammaOne) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hGammaUpper hr₀) (by norm_num)
        _ = 3 * r₀ * GammaOne := by ring
    have hboundB :
        (3 * r₀ * GammaOne) * bminus ≤ (3 * r₀ * GammaOne) * Bhat :=
      mul_le_mul_of_nonneg_left hBhat
        (mul_nonneg (mul_nonneg (by positivity) hr₀) hGammaOne0)
    calc
      3 * r * GammaZ * bminus = (3 * r * GammaZ) * bminus := by ring
      _ ≤ (3 * r₀ * GammaOne) * bminus :=
        mul_le_mul_of_nonneg_right hrg hb
      _ ≤ (3 * r₀ * GammaOne) * Bhat := hboundB
      _ = 3 * r₀ * GammaOne * Bhat := by ring
      _ ≤ cDelta := hAbsorb
  have hquad :
      GammaLo * bminus * (m - zbar) ^ 2 ≤
        GammaZ * bminus * (z - zbar) ^ 2 + cDelta * s := by
    have hmul := mul_le_mul_of_nonneg_left hgeom
      (mul_nonneg hGammaLo hb)
    have hcoeff : GammaLo * bminus ≤ GammaZ * bminus :=
      mul_le_mul_of_nonneg_right hGamma hb
    have herror : GammaLo * bminus * (3 * r * s) ≤ cDelta * s := by
      have hRprod' : GammaLo * bminus * (3 * r) ≤ cDelta := by
        calc
          GammaLo * bminus * (3 * r) ≤ GammaZ * bminus * (3 * r) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
          _ = 3 * r * GammaZ * bminus := by ring
          _ ≤ cDelta := hRprod
      nlinarith [mul_le_mul_of_nonneg_right hRprod' hs]
    nlinarith [hmul, hcoeff, herror]
  have hepsbound : GammaLo * eps ≤ GammaZ * eps :=
    mul_le_mul_of_nonneg_right hGamma heps
  nlinarith [hquad, hepsbound]

/-- Raising the manuscript's coefficient `C` by epsilon adds exactly the
diagonal comparison coefficient `Gamma(sqrt(xy))` to the weighted incentive. -/
theorem modelIncentive_weighted_perturbation
    (τ ρ η γ C eps x y : ℝ) (hxy : 0 < x * y) :
    x * modelIncentive τ ρ η γ (C + eps) x y =
      x * modelIncentive τ ρ η γ C x y +
        eps * Gamma ρ γ (Real.sqrt (x * y)) := by
  have hpow := rpow_mul_sub_one (x * y) γ hxy
  have hroot :
      Real.rpow (Real.sqrt (x * y)) (2 * γ) =
        Real.rpow (x * y) γ := by
    have hpow2 :
        Real.rpow (Real.sqrt (x * y)) (2 : ℝ) = x * y := by
      calc
        Real.rpow (Real.sqrt (x * y)) (2 : ℝ) =
            (Real.sqrt (x * y)) ^ 2 := Real.rpow_natCast _ _
        _ = x * y := Real.sq_sqrt hxy.le
    calc
      Real.rpow (Real.sqrt (x * y)) (2 * γ) =
          Real.rpow (Real.rpow (Real.sqrt (x * y)) 2) γ :=
        Real.rpow_mul (Real.sqrt_nonneg (x * y)) 2 γ
      _ = Real.rpow (x * y) γ := by rw [hpow2]
  have hGamma :
      Gamma ρ γ (Real.sqrt (x * y)) =
        γ * Real.rpow ρ γ * Real.rpow (x * y) γ := by
    unfold Gamma
    rw [hroot]
  have hdiff :
      x * (modelIncentive τ ρ η γ (C + eps) x y -
        modelIncentive τ ρ η γ C x y) =
        eps * γ * Real.rpow ρ γ * Real.rpow (x * y) γ := by
    unfold modelIncentive
    rw [← hpow]
    ring
  rw [hGamma]
  calc
    x * modelIncentive τ ρ η γ (C + eps) x y =
        x * modelIncentive τ ρ η γ C x y +
          x * (modelIncentive τ ρ η γ (C + eps) x y -
            modelIncentive τ ρ η γ C x y) := by ring
    _ = x * modelIncentive τ ρ η γ C x y +
        eps * γ * Real.rpow ρ γ * Real.rpow (x * y) γ := by rw [hdiff]
    _ = x * modelIncentive τ ρ η γ C x y +
        eps * (γ * Real.rpow ρ γ * Real.rpow (x * y) γ) := by ring

/-- Conditional connection from the exact planar ODE to the manuscript's
sharp local bottleneck speed. The only local comparison input is the
quantitative estimate `cDelta*s ≤ Delta` from Lemma 10.1; no global
`gamma^2` substitute is used. -/
theorem planarODEOn_min_deriv_ge_local_quadratic_of_comparison
    (S τ ρ η γ zbar eps r r₀ bminus Bhat cDelta
      GammaZ GammaLo GammaOne a b : ℝ)
    (p : ℝ → ℝ × ℝ) (t x y z s : ℝ)
    (hS : 0 < S)
    (heps : 0 ≤ eps)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) p a b)
    (ht : t ∈ Icc a b)
    (hstate : (p t).1 = x ∧ (p t).2 = y)
    (hxy : x ≤ y) (hx : 0 < x) (hxypos : 0 < x * y)
    (hz : z = Real.sqrt (x * y))
    (hGammaZ : GammaZ = Gamma ρ γ z)
    (hGammaLo : GammaLo = Gamma ρ γ (zbar - r))
    (hGammaOne : GammaOne = Gamma ρ γ 1)
    (hgeom : (x - zbar) ^ 2 ≤ (z - zbar) ^ 2 + 3 * r * s)
    (hTaylor : bminus * (z - zbar) ^ 2 ≤
      Rtau τ ρ η γ zbar - Rtau τ ρ η γ z)
    (hDelta : cDelta * s ≤
      simpleGhostPairDelta τ ρ η γ zbar (x, y))
    (hAminus :
      diagonalAminus ρ γ zbar r ≤
        x * (1 - x) ^ 2 * GammaLo)
    (hBminus0 : 0 ≤ bminus) (hs : 0 ≤ s)
    (hGammaLo0 : 0 ≤ GammaLo) (hGamma : GammaLo ≤ GammaZ)
    (hGammaUpper : GammaZ ≤ GammaOne)
    (hBhat : bminus ≤ Bhat) (hBhat0 : 0 ≤ Bhat)
    (hr : 0 ≤ r) (hr₀ : 0 ≤ r₀) (hrr₀ : r ≤ r₀)
    (hAbsorb : 3 * r₀ * GammaOne * Bhat ≤ cDelta) :
    S * diagonalAminus ρ γ zbar r *
        (eps + bminus * (x - zbar) ^ 2) ≤
      deriv (fun u => min (p u).1 (p u).2) t := by
  have hTaylor' :
      GammaZ * (eps + bminus * (z - zbar) ^ 2) ≤
        GammaZ * (eps + Rtau τ ρ η γ zbar - Rtau τ ρ η γ z) :=
    mul_le_mul_of_nonneg_left (by nlinarith [hTaylor]) (le_trans hGammaLo0 hGamma)
  have hdiag :
      diagonalDirection τ ρ η γ (Rtau τ ρ η γ zbar) z =
        GammaZ * (Rtau τ ρ η γ zbar - Rtau τ ρ η γ z) := by
    unfold diagonalDirection
    rw [← hGammaZ]
  have hweighted :
      x * modelIncentive τ ρ η γ (Rtau τ ρ η γ zbar + eps) x y =
        simpleGhostPairDelta τ ρ η γ zbar (x, y) +
          GammaZ * (eps + Rtau τ ρ η γ zbar - Rtau τ ρ η γ z) := by
    have hpert := modelIncentive_weighted_perturbation
      τ ρ η γ (Rtau τ ρ η γ zbar) eps x y hxypos
    rw [← hz, ← hGammaZ] at hpert
    rw [hpert]
    dsimp [simpleGhostPairDelta, simpleGhostPairDiagonal]
    rw [← hz]
    rw [hdiag]
    ring
  have hbracket :
      GammaLo * (eps + bminus * (x - zbar) ^ 2) ≤
        x * modelIncentive τ ρ η γ
          (Rtau τ ρ η γ zbar + eps) x y := by
    have habsorb := insideNeighborhood_absorption
      x z zbar s r r₀ eps bminus Bhat cDelta GammaZ GammaLo GammaOne
      hgeom heps hBminus0 hs hr hr₀ hrr₀ hGammaLo0 hGamma hGammaUpper
      hBhat hBhat0 hAbsorb
    linarith [hDelta, hTaylor', hweighted]
  have hfactor : 0 ≤ S * x * (1 - x) ^ 2 :=
    mul_nonneg (mul_nonneg hS.le hx.le) (sq_nonneg _)
  have hfield :
      S * x * (1 - x) ^ 2 *
        (x * modelIncentive τ ρ η γ
          (Rtau τ ρ η γ zbar + eps) x y) =
        (planarVectorField S τ ρ η γ
          (Rtau τ ρ η γ zbar + eps) x y).1 := by
    rw [planarVectorField_fst]
    ring
  have hmin := planarODEOn_min_hasDerivAt S τ ρ η γ
    (Rtau τ ρ η γ zbar + eps) p a b t htraj ht
  rw [hstate.1, hstate.2] at hmin
  have hderiv :
      deriv (fun u => min (p u).1 (p u).2) t =
        (planarVectorField S τ ρ η γ
          (Rtau τ ρ η γ zbar + eps) x y).1 := by
    rw [hmin.deriv]
    simp [hxy]
  rw [hderiv, ← hfield]
  calc
    S * diagonalAminus ρ γ zbar r *
        (eps + bminus * (x - zbar) ^ 2) ≤
      S * (x * (1 - x) ^ 2 * GammaLo) *
        (eps + bminus * (x - zbar) ^ 2) := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hAminus hS.le
          · positivity
    _ ≤ S * x * (1 - x) ^ 2 *
        (x * modelIncentive τ ρ η γ
          (Rtau τ ρ η γ zbar + eps) x y) := by
          have hmul := mul_le_mul_of_nonneg_left hbracket hfactor
          nlinarith

/-- The manuscript's `L_min = min_[q-,q+] L(q)`, represented by the infimum
of the continuous power-weighting quantity on the specified compact interval.
The interval is required to lie in `(0,1)`. -/
noncomputable def powerWeightLIntervalInf
    (γ qMinus qPlus : ℝ) : ℝ :=
  sInf (powerWeightL γ '' Icc qMinus qPlus)

/-- Every value of the manuscript's `L(q)` on the compact comparison range
lies above the exact interval minimum. -/
theorem powerWeightLIntervalInf_le
    (γ qMinus qPlus q : ℝ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hqMinus : 0 < qMinus) (hqPlus : qPlus ≤ 1)
    (hinterval : qMinus ≤ qPlus)
    (hq : q ∈ Icc qMinus qPlus) :
    powerWeightLIntervalInf γ qMinus qPlus ≤ powerWeightL γ q := by
  let values := powerWeightL γ '' Icc qMinus qPlus
  let lower := γ ^ 2 * Real.rpow qPlus (γ - 1)
  have hqPlusPos : 0 < qPlus := lt_of_lt_of_le hqMinus hinterval
  have hlower : ∀ q ∈ Icc qMinus qPlus, lower ≤ powerWeightL γ q := by
    intro q hq
    exact (powerWeightL_lower_bound γ q qPlus hγ hγ1
      (lt_of_lt_of_le hqMinus hq.1) hqPlusPos hq.2 hqPlus).1
  have hbdd : BddBelow values := by
    refine ⟨lower, ?_⟩
    rintro v ⟨u, hu, rfl⟩
    exact hlower u hu
  have hmem : powerWeightL γ q ∈ values := ⟨q, hq, rfl⟩
  exact csInf_le hbdd hmem

/-- Positivity of the exact manuscript `L_min` follows from the power
weighting lower bound on any compact interval contained in `(0,1)`. -/
theorem powerWeightLIntervalInf_pos
    (γ qMinus qPlus : ℝ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hqMinus : 0 < qMinus) (hqPlus : qPlus ≤ 1)
    (hinterval : qMinus ≤ qPlus) :
    0 < powerWeightLIntervalInf γ qMinus qPlus := by
  let values := powerWeightL γ '' Icc qMinus qPlus
  let lower := γ ^ 2 * Real.rpow qPlus (γ - 1)
  have hqPlusPos : 0 < qPlus := lt_of_lt_of_le hqMinus hinterval
  have hnonempty : values.Nonempty := by
    exact ⟨powerWeightL γ qMinus, ⟨qMinus, ⟨le_rfl, hinterval⟩, rfl⟩⟩
  have hbelow : BddBelow values := by
    refine ⟨lower, ?_⟩
    rintro v ⟨q, hq, rfl⟩
    exact (powerWeightL_lower_bound γ q qPlus hγ hγ1
      (lt_of_lt_of_le hqMinus hq.1) hqPlusPos hq.2 hqPlus).1
  have hlower : lower ≤ sInf values := by
    apply le_csInf hnonempty
    rintro v ⟨q, hq, rfl⟩
    exact (powerWeightL_lower_bound γ q qPlus hγ hγ1
      (lt_of_lt_of_le hqMinus hq.1) hqPlusPos hq.2 hqPlus).1
  have hlowerpos : 0 < lower :=
    (powerWeightL_lower_bound γ qMinus qPlus hγ hγ1 hqMinus
      hqPlusPos hinterval hqPlus).2
  exact lt_of_lt_of_le hlowerpos hlower

/-- The exact quantitative comparison along an exponential curve, with the
manuscript's `L_min` over a fixed compact `Q_k` range. -/
theorem modelComparisonDeltaOnPath_ge_Lmin
    (τ ρ η γ C z s x qMinus qPlus : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hs : 0 ≤ s)
    (hqMinus : 0 < qMinus) (hqPlus : qPlus ≤ 1)
    (hqInterval : qMinus ≤ qPlus)
    (hx : 0 ≤ x)
    (hpath : ∀ u ∈ Icc (0 : ℝ) s,
      0 < comparisonPathX z u ∧
        comparisonPathX z u < 1 ∧
          0 < comparisonPathY z u ∧ comparisonPathY z u ≤ 1)
    (hXlower : ∀ u ∈ Icc (0 : ℝ) s, x ≤ comparisonPathX z u)
    (hQrange : ∀ u ∈ Icc (0 : ℝ) s,
      Q1 ρ η (comparisonPathX z u) (comparisonPathY z u) ∈
          Icc qMinus qPlus ∧
        Q2 ρ η (comparisonPathX z u) (comparisonPathY z u) ∈
          Icc qMinus qPlus ∧
        Q3 ρ η (comparisonPathX z u) (comparisonPathY z u) ∈
          Icc qMinus qPlus) :
    modelComparisonDeltaOnPath τ ρ η γ C z s ≥
      x * (1 - τ * η) * powerWeightLIntervalInf γ qMinus qPlus * s := by
  have hcore := modelComparisonDeltaOnPath_ge_integral
    τ ρ η γ C z s hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hs hpath
  have hfactor : 0 ≤ 1 - τ * η := by
    have hτη : τ * η ≤ 1 / 2 := by
      calc
        τ * η ≤ τ * 1 := mul_le_mul_of_nonneg_left hη1 hτ
        _ = τ := by ring
        _ ≤ 1 / 2 := hτ1
    linarith
  let lower := x * (1 - τ * η) *
    powerWeightLIntervalInf γ qMinus qPlus
  have hlowernonneg : 0 ≤ lower := by
    have hLmin : 0 < powerWeightLIntervalInf γ qMinus qPlus :=
      powerWeightLIntervalInf_pos γ qMinus qPlus hγ hγ1
        hqMinus hqPlus hqInterval
    dsimp [lower]
    positivity
  have hintegrand : ∀ u ∈ Icc (0 : ℝ) s,
      lower ≤ comparisonPathLIntegrand τ η γ ρ z u := by
    intro u hu
    have hQ := hQrange u hu
    have hL1 := powerWeightLIntervalInf_le γ qMinus qPlus
      (Q1 ρ η (comparisonPathX z u) (comparisonPathY z u))
      hγ hγ1 hqMinus hqPlus hqInterval hQ.1
    have hL2 := powerWeightLIntervalInf_le γ qMinus qPlus
      (Q2 ρ η (comparisonPathX z u) (comparisonPathY z u))
      hγ hγ1 hqMinus hqPlus hqInterval hQ.2.1
    have hL3 := powerWeightLIntervalInf_le γ qMinus qPlus
      (Q3 ρ η (comparisonPathX z u) (comparisonPathY z u))
      hγ hγ1 hqMinus hqPlus hqInterval hQ.2.2
    have hLmin : powerWeightLIntervalInf γ qMinus qPlus ≤
        min (powerWeightL γ
          (Q1 ρ η (comparisonPathX z u) (comparisonPathY z u)))
        (min (powerWeightL γ
          (Q2 ρ η (comparisonPathX z u) (comparisonPathY z u)))
          (powerWeightL γ
            (Q3 ρ η (comparisonPathX z u) (comparisonPathY z u)))) := by
      apply le_min
      · exact hL1
      · apply le_min
        · exact hL2
        · exact hL3
    have hpathfactor :
        0 ≤ comparisonPathX z u * (1 - τ * η) :=
      mul_nonneg (le_of_lt (hpath u hu).1) hfactor
    have hcoef : x * (1 - τ * η) ≤
        comparisonPathX z u * (1 - τ * η) :=
      mul_le_mul_of_nonneg_right (hXlower u hu) hfactor
    dsimp [lower, comparisonPathLIntegrand]
    calc
      x * (1 - τ * η) * powerWeightLIntervalInf γ qMinus qPlus ≤
          (comparisonPathX z u * (1 - τ * η)) *
            powerWeightLIntervalInf γ qMinus qPlus :=
        mul_le_mul_of_nonneg_right hcoef
          (le_of_lt (powerWeightLIntervalInf_pos γ qMinus qPlus
            hγ hγ1 hqMinus hqPlus hqInterval))
      _ ≤ (comparisonPathX z u * (1 - τ * η)) *
          min (powerWeightL γ
            (Q1 ρ η (comparisonPathX z u) (comparisonPathY z u)))
          (min (powerWeightL γ
            (Q2 ρ η (comparisonPathX z u) (comparisonPathY z u)))
            (powerWeightL γ
              (Q3 ρ η (comparisonPathX z u) (comparisonPathY z u)))) :=
        mul_le_mul_of_nonneg_left hLmin hpathfactor
  have hconstInt :
      IntervalIntegrable (fun _ : ℝ => lower)
        MeasureTheory.volume 0 s := intervalIntegrable_const
  have hInt := intervalIntegral.integral_mono_on hs
    hconstInt hcore.2 hintegrand
  have hInt' :
      lower * s ≤
        ∫ u in (0 : ℝ)..s,
          comparisonPathLIntegrand τ η γ ρ z u := by
    calc
      lower * s = ∫ u in (0 : ℝ)..s, (fun _ : ℝ => lower) u := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ ≤ ∫ u in (0 : ℝ)..s,
          comparisonPathLIntegrand τ η γ ρ z u := hInt
  change modelComparisonDeltaOnPath τ ρ η γ C z s ≥ lower * s
  exact hInt'.trans hcore.1

/-- Every primitive payoff block on the positive probability box lies in
the explicit compact interval
`[rho*m0^2, 1-(1-rho)*m0^2]`. This supplies the fixed compact `Q_k` range
used by the manuscript's local `L_min`, without replacing it by a global
power of `gamma`. -/
theorem Q123_bounds_on_positive_box
    (ρ η m₀ x y : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hm₀ : 0 < m₀)
    (hmx : m₀ ≤ x) (hx1 : x ≤ 1)
    (hmy : m₀ ≤ y) (hy1 : y ≤ 1) :
    ρ * m₀ ^ 2 ≤ Q1 ρ η x y ∧
      Q1 ρ η x y ≤ 1 - (1 - ρ) * m₀ ^ 2 ∧
    ρ * m₀ ^ 2 ≤ Q2 ρ η x y ∧
      Q2 ρ η x y ≤ 1 - (1 - ρ) * m₀ ^ 2 ∧
    ρ * m₀ ^ 2 ≤ Q3 ρ η x y ∧
      Q3 ρ η x y ≤ 1 - (1 - ρ) * m₀ ^ 2 := by
  have hx0 : 0 ≤ x := le_trans hm₀.le hmx
  have hy0 : 0 ≤ y := le_trans hm₀.le hmy
  have hxy : m₀ ^ 2 ≤ x * y := by
    calc
      m₀ ^ 2 = m₀ * m₀ := by ring
      _ ≤ x * m₀ := mul_le_mul_of_nonneg_right hmx hm₀.le
      _ ≤ x * y := mul_le_mul_of_nonneg_left hmy hx0
  have hxy0 : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hxcomp : 0 ≤ 1 - x := by linarith
  have hycomp : 0 ≤ 1 - y := by linarith
  have hrhoc : 0 ≤ 1 - ρ := by linarith
  have hetac : 0 ≤ 1 - η := by linarith
  have hQ3lower : ρ * m₀ ^ 2 ≤ Q3 ρ η x y := by
    unfold Q3
    nlinarith [mul_le_mul_of_nonneg_left hxy hρ.le,
      mul_nonneg hxcomp hycomp]
  have hQ2lower : ρ * m₀ ^ 2 ≤ Q2 ρ η x y := by
    unfold Q2
    nlinarith [hQ3lower, mul_nonneg (mul_nonneg hη hxcomp) hy0]
  have hQ1lower : ρ * m₀ ^ 2 ≤ Q1 ρ η x y := by
    unfold Q1
    nlinarith [hQ3lower,
      mul_nonneg (mul_nonneg hη hx0) hycomp,
      mul_nonneg (mul_nonneg hη hxcomp) hy0]
  have hQ1id :
      1 - Q1 ρ η x y =
        (1 - ρ) * x * y + (1 - η) * x * (1 - y) +
          (1 - η) * (1 - x) * y := by
    unfold Q1
    ring
  have hQ2id :
      1 - Q2 ρ η x y =
        (1 - ρ) * x * y + x * (1 - y) +
          (1 - η) * (1 - x) * y := by
    unfold Q2
    ring
  have hQ3id :
      1 - Q3 ρ η x y =
        (1 - ρ) * x * y + x * (1 - y) + (1 - x) * y := by
    unfold Q3
    ring
  have hgap : (1 - ρ) * m₀ ^ 2 ≤ (1 - ρ) * x * y := by
    calc
      (1 - ρ) * m₀ ^ 2 ≤ (1 - ρ) * (x * y) :=
        mul_le_mul_of_nonneg_left hxy hrhoc
      _ = (1 - ρ) * x * y := by ring
  have hQ1upper : Q1 ρ η x y ≤ 1 - (1 - ρ) * m₀ ^ 2 := by
    nlinarith [hQ1id, hgap, mul_nonneg (mul_nonneg hetac hx0) hycomp,
      mul_nonneg (mul_nonneg hetac hxcomp) hy0]
  have hQ2upper : Q2 ρ η x y ≤ 1 - (1 - ρ) * m₀ ^ 2 := by
    nlinarith [hQ2id, hgap, mul_nonneg hx0 hycomp,
      mul_nonneg (mul_nonneg hetac hxcomp) hy0]
  have hQ3upper : Q3 ρ η x y ≤ 1 - (1 - ρ) * m₀ ^ 2 := by
    nlinarith [hQ3id, hgap, mul_nonneg hx0 hycomp,
      mul_nonneg hxcomp hy0]
  exact ⟨hQ1lower, hQ1upper, hQ2lower, hQ2upper,
    hQ3lower, hQ3upper⟩

/-- Every point on a comparison curve between an ordered state pair remains
in the same positive probability box as its smaller-coordinate endpoint. -/
theorem comparisonPath_Qs_in_positive_box
    (ρ η m₀ x z s u : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hm₀ : 0 < m₀) (hm₀1 : m₀ ≤ 1)
    (hz : 0 < z)
    (hx : m₀ ≤ x) (hu : u ∈ Icc (0 : ℝ) s)
    (hpath : 0 < comparisonPathX z u ∧
      comparisonPathX z u < 1 ∧
        0 < comparisonPathY z u ∧ comparisonPathY z u ≤ 1)
    (hXlower : x ≤ comparisonPathX z u) :
    let qMinus := ρ * m₀ ^ 2
    let qPlus := 1 - (1 - ρ) * m₀ ^ 2
    Q1 ρ η (comparisonPathX z u) (comparisonPathY z u) ∈
        Icc qMinus qPlus ∧
      Q2 ρ η (comparisonPathX z u) (comparisonPathY z u) ∈
        Icc qMinus qPlus ∧
      Q3 ρ η (comparisonPathX z u) (comparisonPathY z u) ∈
        Icc qMinus qPlus := by
  have hXlo : m₀ ≤ comparisonPathX z u := le_trans hx hXlower
  have hexp : Real.exp (-u) ≤ Real.exp u :=
    Real.exp_le_exp.mpr (by
      have hu0 := hu.1
      linarith)
  have hXY : comparisonPathX z u ≤ comparisonPathY z u := by
    unfold comparisonPathX comparisonPathY
    exact mul_le_mul_of_nonneg_left hexp hz.le
  have hYlo : m₀ ≤ comparisonPathY z u := le_trans hXlo hXY
  have hQ := Q123_bounds_on_positive_box ρ η m₀
    (comparisonPathX z u) (comparisonPathY z u)
    hρ hρ1 hη hη1 hm₀ hXlo (le_of_lt hpath.2.1) hYlo hpath.2.2.2
  rcases hQ with ⟨hq1l, hq1u, hq2l, hq2u, hq3l, hq3u⟩
  exact ⟨⟨hq1l, hq1u⟩, ⟨hq2l, hq2u⟩, ⟨hq3l, hq3u⟩⟩

/-- Quantitative comparison for an actual ordered state pair. The fixed
`Q_k` interval is derived from the manuscript's compact positive probability
box, and the coefficient is its exact `L_min`, not the global `gamma^2`
estimate. -/
theorem simpleGhostPairDelta_ge_Lmin
    (τ ρ η γ m₀ zbar x y : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hm₀ : 0 < m₀) (hm₀1 : m₀ ≤ 1)
    (hx : m₀ ≤ x) (hxpos : 0 < x)
    (hxy : x ≤ y) (hy1 : y ≤ 1) :
    simpleGhostPairDelta τ ρ η γ zbar (x, y) ≥
      x * (1 - τ * η) *
        powerWeightLIntervalInf γ (ρ * m₀ ^ 2)
          (1 - (1 - ρ) * m₀ ^ 2) *
        (Real.log (y / x) / 2) := by
  let qMinus := ρ * m₀ ^ 2
  let qPlus := 1 - (1 - ρ) * m₀ ^ 2
  have hqMinus : 0 < qMinus := by
    dsimp [qMinus]
    positivity
  have hqPlusOne : qPlus ≤ 1 := by
    dsimp [qPlus]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - ρ) (sq_nonneg m₀)]
  have hqInterval : qMinus ≤ qPlus := by
    have hm₀sq : m₀ ^ 2 ≤ 1 := by nlinarith [sq_nonneg m₀]
    dsimp [qMinus, qPlus]
    nlinarith [mul_nonneg (by linarith : 0 ≤ ρ) (sq_nonneg m₀),
      mul_nonneg (by linarith : 0 ≤ 1 - ρ) (sq_nonneg m₀), hm₀sq]
  by_cases hxyEq : x = y
  · subst y
    have hroot : Real.sqrt (x * x) = x := by
      rw [show x * x = x ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_nonneg]
      exact le_trans hm₀.le hx
    have hdiag := modelIncentive_diagonal_direction τ ρ η γ
      (Rtau τ ρ η γ zbar) x hρ hxpos
    have hDelta :
        simpleGhostPairDelta τ ρ η γ zbar (x, x) = 0 := by
      simp [simpleGhostPairDelta, simpleGhostPairDiagonal, hroot, hdiag]
    simp [hDelta]
  · have hxyLt : x < y := lt_of_le_of_ne hxy hxyEq
    let z := Real.sqrt (x * y)
    let s := Real.log (y / x) / 2
    have hypos : 0 < y := lt_trans hxpos hxyLt
    have hz : 0 < z := Real.sqrt_pos.2 (mul_pos hxpos hypos)
    have hs : 0 < s := by
      dsimp [s]
      have hratio : 1 < y / x := (one_lt_div hxpos).2 hxyLt
      exact div_pos (Real.log_pos hratio) (by norm_num)
    have hEndpoints :=
      comparisonPath_endpoints_of_positive_pair x y hxpos hypos
    have hpath : ∀ u ∈ Icc (0 : ℝ) s,
        0 < comparisonPathX z u ∧
          comparisonPathX z u < 1 ∧
            0 < comparisonPathY z u ∧ comparisonPathY z u ≤ 1 := by
      intro u hu
      have hu0 := hu.1
      have hus := hu.2
      have hXpos : 0 < comparisonPathX z u := by
        unfold comparisonPathX
        exact mul_pos hz (Real.exp_pos _)
      have hYpos : 0 < comparisonPathY z u := by
        unfold comparisonPathY
        exact mul_pos hz (Real.exp_pos _)
      have hXleZ : comparisonPathX z u ≤ z := by
        have hexp : Real.exp (-u) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith [hu.1])
        unfold comparisonPathX
        calc
          z * Real.exp (-u) ≤ z * 1 :=
            mul_le_mul_of_nonneg_left hexp hz.le
          _ = z := by ring
      have hzY : z < y := by
        dsimp [z]
        apply (Real.sqrt_lt (mul_nonneg hxpos.le hypos.le) hypos.le).2
        nlinarith
      have hXlt : comparisonPathX z u < 1 :=
        lt_of_le_of_lt hXleZ (hzY.trans_le hy1)
      have hYle : comparisonPathY z u ≤ y := by
        rw [← hEndpoints.2]
        unfold comparisonPathY
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr hus) hz.le
      exact ⟨hXpos, hXlt, hYpos, hYle.trans hy1⟩
    have hXlower : ∀ u ∈ Icc (0 : ℝ) s,
        x ≤ comparisonPathX z u := by
      intro u hu
      rw [← hEndpoints.1]
      unfold comparisonPathX
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg hu.2)) hz.le
    have hQrange : ∀ u ∈ Icc (0 : ℝ) s,
        Q1 ρ η (comparisonPathX z u) (comparisonPathY z u) ∈
            Icc qMinus qPlus ∧
          Q2 ρ η (comparisonPathX z u) (comparisonPathY z u) ∈
            Icc qMinus qPlus ∧
          Q3 ρ η (comparisonPathX z u) (comparisonPathY z u) ∈
            Icc qMinus qPlus := by
      intro u hu
      exact comparisonPath_Qs_in_positive_box ρ η m₀ x z s u
        hρ hρ1 hη hη1 hm₀ hm₀1 hz hx hu (hpath u hu) (hXlower u hu)
    have hcomp := modelComparisonDeltaOnPath_ge_Lmin
      τ ρ η γ (Rtau τ ρ η γ zbar) z s x qMinus qPlus
      hτ hτ1 hρ hρ1.le hη hη1 hγ hγ1 hs.le
      hqMinus hqPlusOne hqInterval hxpos.le hpath hXlower hQrange
    have hdelta :
        modelComparisonDeltaOnPath τ ρ η γ
          (Rtau τ ρ η γ zbar) z s =
          simpleGhostPairDelta τ ρ η γ zbar (x, y) := by
      have hends := hEndpoints
      simpa [modelComparisonDeltaOnPath, simpleGhostPairDelta,
        simpleGhostPairDiagonal, z, s, hends.1, hends.2]
    rw [hdelta] at hcomp
    simpa [qMinus, qPlus, z, s] using hcomp

/-- The manuscript's local comparison constant for the explicit compact
`Q_k` range, `cDelta = (1-tau*eta) m0 L_min`. -/
noncomputable def simpleGhostLocalCdelta
    (τ η ρ γ m₀ : ℝ) : ℝ :=
  (1 - τ * η) * m₀ *
    powerWeightLIntervalInf γ (ρ * m₀ ^ 2)
      (1 - (1 - ρ) * m₀ ^ 2)

/-- Lemma 10.1's exact local linear comparison estimate for every ordered
pair in the compact probability box. -/
theorem simpleGhostPairDelta_ge_local_linear
    (τ ρ η γ m₀ zbar x y s : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hm₀ : 0 < m₀) (hm₀1 : m₀ ≤ 1)
    (hx : m₀ ≤ x) (hxpos : 0 < x)
    (hxy : x ≤ y) (hy1 : y ≤ 1)
    (hs : 0 ≤ s) (hsEq : s = Real.log (y / x) / 2) :
    simpleGhostLocalCdelta τ η ρ γ m₀ * s ≤
      simpleGhostPairDelta τ ρ η γ zbar (x, y) := by
  have hpair := simpleGhostPairDelta_ge_Lmin τ ρ η γ m₀ zbar x y
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hm₀ hm₀1 hx hxpos hxy hy1
  have hητ : 0 ≤ 1 - τ * η := by
    have hτη : τ * η ≤ 1 / 2 := by
      calc
        τ * η ≤ τ * 1 := mul_le_mul_of_nonneg_left hη1 hτ
        _ = τ := by ring
        _ ≤ 1 / 2 := hτ1
    linarith
  have hm₀sq : m₀ ^ 2 ≤ 1 := by nlinarith [sq_nonneg m₀]
  have hLpos : 0 < powerWeightLIntervalInf γ
      (ρ * m₀ ^ 2) (1 - (1 - ρ) * m₀ ^ 2) := by
    apply powerWeightLIntervalInf_pos γ
    · exact hγ
    · exact hγ1
    · positivity
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - ρ) (sq_nonneg m₀)]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ ρ) (sq_nonneg m₀),
        mul_nonneg (by linarith : 0 ≤ 1 - ρ) (sq_nonneg m₀), hm₀sq]
  have hcoef : 0 ≤ (1 - τ * η) *
      powerWeightLIntervalInf γ (ρ * m₀ ^ 2)
        (1 - (1 - ρ) * m₀ ^ 2) :=
    mul_nonneg hητ hLpos.le
  have hscale :
      simpleGhostLocalCdelta τ η ρ γ m₀ * s ≤
        x * (1 - τ * η) *
          powerWeightLIntervalInf γ (ρ * m₀ ^ 2)
            (1 - (1 - ρ) * m₀ ^ 2) * s := by
    rw [simpleGhostLocalCdelta]
    calc
      ((1 - τ * η) *
          m₀ *
          powerWeightLIntervalInf γ (ρ * m₀ ^ 2)
            (1 - (1 - ρ) * m₀ ^ 2)) * s =
        ((1 - τ * η) *
          powerWeightLIntervalInf γ (ρ * m₀ ^ 2)
            (1 - (1 - ρ) * m₀ ^ 2) * m₀) * s := by ring
      _ ≤
        ((1 - τ * η) *
          powerWeightLIntervalInf γ (ρ * m₀ ^ 2)
            (1 - (1 - ρ) * m₀ ^ 2) * x) * s :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx hcoef) hs
      _ = x * (1 - τ * η) *
          powerWeightLIntervalInf γ (ρ * m₀ ^ 2)
            (1 - (1 - ρ) * m₀ ^ 2) * s := by ring
  have hscale' :
      simpleGhostLocalCdelta τ η ρ γ m₀ * s ≤
        x * (1 - τ * η) *
          powerWeightLIntervalInf γ (ρ * m₀ ^ 2)
            (1 - (1 - ρ) * m₀ ^ 2) * (Real.log (y / x) / 2) := by
    calc
      simpleGhostLocalCdelta τ η ρ γ m₀ * s ≤
          x * (1 - τ * η) *
            powerWeightLIntervalInf γ (ρ * m₀ ^ 2)
              (1 - (1 - ρ) * m₀ ^ 2) * s := hscale
      _ = x * (1 - τ * η) *
          powerWeightLIntervalInf γ (ρ * m₀ ^ 2)
            (1 - (1 - ρ) * m₀ ^ 2) * (Real.log (y / x) / 2) := by
        rw [hsEq]
  exact hscale'.trans hpair

/-- Every comparison value on the compact separated set lies above its
infimum `Delta_min(r)`. The lower-bound side of `csInf_le` is proved from
the quantitative comparison estimate rather than assumed. -/
theorem simpleGhostDeltaMin_le_pairDelta
    (τ ρ η γ m₀ m₁ zbar r : ℝ) (p : ℝ × ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hp : p ∈ simpleGhostSeparatedSet m₀ m₁ r) :
    simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r ≤
      simpleGhostPairDelta τ ρ η γ zbar p := by
  have hm₀1 : m₀ ≤ 1 :=
    le_of_lt (lt_trans hghost.m₀_lt_zbar
      (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one))
  have hτη : τ * η ≤ 1 / 2 := by
    calc
      τ * η ≤ τ * 1 := mul_le_mul_of_nonneg_left hη1 hτ
      _ = τ := by ring
      _ ≤ 1 / 2 := hτ1
  have hLpos : 0 < powerWeightLIntervalInf γ
      (ρ * m₀ ^ 2) (1 - (1 - ρ) * m₀ ^ 2) := by
    have hm₀1lt : m₀ < 1 :=
      lt_trans hghost.m₀_lt_zbar
        (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)
    have hm₀sq : m₀ ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm₀1lt.le)
        (by linarith [hghost.m₀_pos] : 0 ≤ 1 + m₀)]
    apply powerWeightLIntervalInf_pos γ
    · exact hγ
    · exact hγ1
    · exact mul_pos hρ (sq_pos_of_pos hghost.m₀_pos)
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - ρ) (sq_nonneg m₀)]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ ρ) (sq_nonneg m₀),
        mul_nonneg (by linarith : 0 ≤ 1 - ρ) (sq_nonneg m₀), hm₀sq]
  have hcdelta : 0 ≤ simpleGhostLocalCdelta τ η ρ γ m₀ := by
    unfold simpleGhostLocalCdelta
    exact mul_nonneg
      (mul_nonneg (by linarith [hτη]) hghost.m₀_pos.le)
      hLpos.le
  have hnonneg :
      ∀ q ∈ simpleGhostSeparatedSet m₀ m₁ r,
        0 ≤ simpleGhostPairDelta τ ρ η γ zbar q := by
    intro q hq
    change q ∈ simpleGhostCompactStateSet m₀ m₁ ∧
      r ≤ simpleGhostPairAsymmetry m₀ q at hq
    have hbounds := simpleGhostPair_bounds m₀ m₁ q hq.1
    have hsEq := simpleGhostPairAsymmetry_eq_log_ratio
      m₀ m₁ q hghost.m₀_pos hq.1
    have hratio : 1 ≤ q.2 / q.1 :=
      (one_le_div (lt_of_lt_of_le hghost.m₀_pos hbounds.1)).2
        hbounds.2.2.1
    have hs : 0 ≤ Real.log (q.2 / q.1) / 2 :=
      div_nonneg (Real.log_nonneg hratio) (by norm_num)
    have hcmp := simpleGhostPairDelta_ge_local_linear
      τ ρ η γ m₀ zbar q.1 q.2 (Real.log (q.2 / q.1) / 2)
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost.m₀_pos hm₀1
      hbounds.1 (lt_of_lt_of_le hghost.m₀_pos hbounds.1)
      hbounds.2.2.1 hbounds.2.2.2 hs rfl
    exact le_trans (mul_nonneg hcdelta hs) hcmp
  have hbdd :
      BddBelow
        (simpleGhostPairDelta τ ρ η γ zbar ''
          simpleGhostSeparatedSet m₀ m₁ r) := by
    refine ⟨0, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    exact hnonneg q hq
  have hmem :
      simpleGhostPairDelta τ ρ η γ zbar p ∈
        simpleGhostPairDelta τ ρ η γ zbar ''
          simpleGhostSeparatedSet m₀ m₁ r :=
    ⟨p, hp, rfl⟩
  unfold simpleGhostDeltaMin
  exact csInf_le hbdd hmem

/-- ODE speed estimate with the local comparison bound discharged from the
manuscript's explicit compact `Q_k` range. The Taylor and radius/absorption
inputs remain explicit; they are not inferred from the comparison estimate. -/
theorem planarODEOn_min_deriv_ge_local_quadratic_of_pair_comparison
    (S τ ρ η γ zbar eps r r₀ bminus Bhat cDelta
      GammaZ GammaLo GammaOne a b m₀ : ℝ)
    (p : ℝ → ℝ × ℝ) (t x y z s : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hm₀ : 0 < m₀) (hm₀1 : m₀ ≤ 1) (hm₀x : m₀ ≤ x)
    (hcDelta : cDelta = simpleGhostLocalCdelta τ η ρ γ m₀)
    (hS : 0 < S) (heps : 0 ≤ eps)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) p a b)
    (ht : t ∈ Icc a b)
    (hstate : (p t).1 = x ∧ (p t).2 = y)
    (hxy : x ≤ y) (hx : 0 < x) (hxypos : 0 < x * y)
    (hy1 : y ≤ 1)
    (hz : z = Real.sqrt (x * y))
    (hs : 0 ≤ s) (hsEq : s = Real.log (y / x) / 2)
    (hGammaZ : GammaZ = Gamma ρ γ z)
    (hGammaLo : GammaLo = Gamma ρ γ (zbar - r))
    (hGammaOne : GammaOne = Gamma ρ γ 1)
    (hgeom : (x - zbar) ^ 2 ≤ (z - zbar) ^ 2 + 3 * r * s)
    (hTaylor : bminus * (z - zbar) ^ 2 ≤
      Rtau τ ρ η γ zbar - Rtau τ ρ η γ z)
    (hAminus :
      diagonalAminus ρ γ zbar r ≤
        x * (1 - x) ^ 2 * GammaLo)
    (hBminus0 : 0 ≤ bminus)
    (hGammaLo0 : 0 ≤ GammaLo) (hGamma : GammaLo ≤ GammaZ)
    (hGammaUpper : GammaZ ≤ GammaOne)
    (hBhat : bminus ≤ Bhat) (hBhat0 : 0 ≤ Bhat)
    (hr : 0 ≤ r) (hr₀ : 0 ≤ r₀) (hrr₀ : r ≤ r₀)
    (hAbsorb : 3 * r₀ * GammaOne * Bhat ≤ cDelta) :
    S * diagonalAminus ρ γ zbar r *
        (eps + bminus * (x - zbar) ^ 2) ≤
      deriv (fun u => min (p u).1 (p u).2) t := by
  have hDelta : cDelta * s ≤
      simpleGhostPairDelta τ ρ η γ zbar (x, y) := by
    rw [hcDelta]
    exact simpleGhostPairDelta_ge_local_linear
      τ ρ η γ m₀ zbar x y s
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hm₀ hm₀1 hm₀x hx hxy hy1 hs hsEq
  exact planarODEOn_min_deriv_ge_local_quadratic_of_comparison
    S τ ρ η γ zbar eps r r₀ bminus Bhat cDelta
      GammaZ GammaLo GammaOne a b p t x y z s
      hS heps htraj ht hstate hxy hx hxypos hz
      hGammaZ hGammaLo hGammaOne hgeom hTaylor hDelta hAminus
      hBminus0 hs hGammaLo0 hGamma hGammaUpper hBhat hBhat0
      hr hr₀ hrr₀ hAbsorb

/-- `Gamma(z)` is increasing on the nonnegative axis under the manuscript's
power-weighting range. -/
theorem Gamma_mono_on_nonneg
    (ρ γ z₁ z₂ : ℝ)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) :
    Gamma ρ γ z₁ ≤ Gamma ρ γ z₂ := by
  have hexp : 0 ≤ 2 * γ := by positivity
  have hpow := Real.rpow_le_rpow hz₁ hz₁₂ hexp
  unfold Gamma
  exact mul_le_mul_of_nonneg_left hpow
    (mul_nonneg hγ (Real.rpow_nonneg hρ γ))

/-- In `N_r`, the exact manuscript Gamma ordering follows from
`zbar-r ≤ z ≤ 1`; it need not be supplied as an independent hypothesis. -/
theorem Gamma_ordering_on_neighborhood
    (ρ γ zbar r z : ℝ)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hlo : 0 ≤ zbar - r) (hloz : zbar - r ≤ z)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Gamma ρ γ (zbar - r) ≤ Gamma ρ γ z ∧
      Gamma ρ γ z ≤ Gamma ρ γ 1 :=
  ⟨Gamma_mono_on_nonneg ρ γ (zbar - r) z hρ hγ hlo hloz,
    Gamma_mono_on_nonneg ρ γ z 1 hρ hγ hz0 hz1⟩

/-- Positivity of the exact manuscript coefficient
`cDelta = (1-tau*eta) m0 L_min` under the standing parameter assumptions. -/
theorem simpleGhostLocalCdelta_pos
    (τ η ρ γ m₀ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hm₀ : 0 < m₀) (hm₀1 : m₀ ≤ 1) :
    0 < simpleGhostLocalCdelta τ η ρ γ m₀ := by
  have hτη : τ * η ≤ 1 / 2 := by
    calc
      τ * η ≤ τ * 1 := mul_le_mul_of_nonneg_left hη1 hτ
      _ = τ := by ring
      _ ≤ 1 / 2 := hτ1
  have hfactor : 0 < 1 - τ * η := by linarith
  have hqMinus : 0 < ρ * m₀ ^ 2 := by positivity
  have hqPlus : 1 - (1 - ρ) * m₀ ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - ρ) (sq_nonneg m₀)]
  have hm₀sq : m₀ ^ 2 ≤ 1 := by nlinarith [sq_nonneg m₀]
  have hqinterval :
      ρ * m₀ ^ 2 ≤ 1 - (1 - ρ) * m₀ ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ ρ) (sq_nonneg m₀),
      mul_nonneg (by linarith : 0 ≤ 1 - ρ) (sq_nonneg m₀), hm₀sq]
  have hL : 0 < powerWeightLIntervalInf γ (ρ * m₀ ^ 2)
      (1 - (1 - ρ) * m₀ ^ 2) :=
    powerWeightLIntervalInf_pos γ _ _ hγ hγ1 hqMinus hqPlus hqinterval
  unfold simpleGhostLocalCdelta
  exact mul_pos (mul_pos hfactor hm₀) hL

/-- A radius can be chosen to satisfy the manuscript's doubled-window
conditions and the absorption inequality, while retaining the exact
`b_r^-` and `Bhat` curvature coefficients. -/
theorem simpleGhost_absorbing_local_radius
    (τ ρ η γ m₀ zbar m₁ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    ∃ r₀ > 0,
      m₀ < zbar - 2 * r₀ ∧ zbar + 2 * r₀ < m₁ ∧
      (∀ u, |u - zbar| ≤ 2 * r₀ →
        deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) u < 0) ∧
      (∀ r, 0 < r → r ≤ r₀ →
        ∀ z, zbar - r ≤ z → z ≤ zbar + r →
          RtauBminus τ ρ η γ zbar r * (z - zbar) ^ 2 ≤
            Rtau τ ρ η γ zbar - Rtau τ ρ η γ z) ∧
      (∀ r, 0 < r → r ≤ r₀ →
        RtauBminus τ ρ η γ zbar r ≤
          RtauBplus τ ρ η γ zbar (2 * r₀)) ∧
      0 ≤ RtauBplus τ ρ η γ zbar (2 * r₀) ∧
      3 * r₀ * Gamma ρ γ 1 *
        RtauBplus τ ρ η γ zbar (2 * r₀) ≤
          simpleGhostLocalCdelta τ η ρ γ m₀ := by
  obtain ⟨rT, hrT, hleftT, hrightT, hTaylor⟩ :=
    simpleGhost_Rtau_taylor_bounds τ ρ η γ m₀ zbar m₁ hρ hη hghost
  obtain ⟨rC, hrC, hleftC, hrightC, hconcave⟩ :=
    simpleGhost_local_concavity τ ρ η γ m₀ zbar m₁ hρ hη hghost
  let R := min rT rC
  have hRpos : 0 < R := by
    dsimp [R]
    exact lt_min hrT hrC
  have hRleT : R ≤ rT := min_le_left _ _
  have hRleC : R ≤ rC := min_le_right _ _
  have hleftR : m₀ < zbar - 2 * R := by
    dsimp [R]
    have hle : min rT rC ≤ rT := min_le_left _ _
    nlinarith
  have hrightR : zbar + 2 * R < m₁ := by
    dsimp [R]
    have hle : min rT rC ≤ rT := min_le_left _ _
    nlinarith
  have hwindowR : Icc (zbar - R) (zbar + R) ⊆ Ioo 0 1 := by
    intro u hu
    constructor
    · have hlow : zbar - 2 * R < zbar - R := by linarith [hRpos]
      linarith [hleftR, hghost.m₀_pos, hu.1]
    · have hhigh : zbar + R < zbar + 2 * R := by linarith [hRpos]
      linarith [hrightR, hghost.m₁_lt_one, hu.2]
  let Bglobal := RtauBplus τ ρ η γ zbar R
  have hBglobal_pos : 0 < Bglobal := by
    have hcenter : zbar ∈ Icc (zbar - R) (zbar + R) := by
      constructor <;> linarith
    have hcoeff := Rtau_curvature_bounds_by_coefficients
      τ ρ η γ zbar R hρ hη hwindowR zbar hcenter
    have hcurv := simpleGhost_curvature_identity
      τ ρ η γ m₀ zbar m₁ hghost
    have hmag :
        RtauCurvatureMagnitude τ ρ η γ zbar =
          2 * ghostCurvature τ ρ η γ zbar := by
      unfold RtauCurvatureMagnitude
      rw [hcurv.1]
      rw [abs_of_nonpos (by linarith [hcurv.2])]
      ring
    rw [hmag] at hcoeff
    dsimp [Bglobal]
    linarith [hcurv.2, hcoeff.2]
  have hGammaOne : 0 < Gamma ρ γ 1 := by
    unfold Gamma
    exact mul_pos (mul_pos hγ (Real.rpow_pos_of_pos hρ γ))
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1) (2 * γ))
  have hcDelta : 0 < simpleGhostLocalCdelta τ η ρ γ m₀ :=
    simpleGhostLocalCdelta_pos τ η ρ γ m₀ hτ hτ1 hρ hρ1
      hη hη1 hγ hγ1 hghost.m₀_pos
      (le_of_lt (lt_trans hghost.m₀_lt_zbar
        (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)))
  let r₀ := min (R / 2)
    (simpleGhostLocalCdelta τ η ρ γ m₀ /
      (3 * Gamma ρ γ 1 * Bglobal))
  have hr₀ : 0 < r₀ := by
    dsimp [r₀]
    apply lt_min
    · positivity
    · exact div_pos hcDelta (by positivity)
  have hr₀R : r₀ ≤ R / 2 := min_le_left _ _
  have hr₀absorb : r₀ ≤
      simpleGhostLocalCdelta τ η ρ γ m₀ /
        (3 * Gamma ρ γ 1 * Bglobal) := min_le_right _ _
  have h2r₀R : 2 * r₀ ≤ R := by linarith
  have hleft₀ : m₀ < zbar - 2 * r₀ := by linarith [hleftR]
  have hright₀ : zbar + 2 * r₀ < m₁ := by linarith [hrightR]
  have hwindow₀ : Icc (zbar - 2 * r₀) (zbar + 2 * r₀) ⊆ Ioo 0 1 := by
    intro u hu
    have huR : u ∈ Icc (zbar - R) (zbar + R) := by
      constructor <;> linarith [hu.1, hu.2, h2r₀R]
    exact hwindowR huR
  have hBhat_le : RtauBplus τ ρ η γ zbar (2 * r₀) ≤ Bglobal := by
    obtain ⟨u, v, hu, hv, hmin, hmax⟩ :=
      Rtau_curvature_coefficients_attained τ ρ η γ zbar (2 * r₀)
        hρ hη (by positivity) hwindow₀
    have hvR : v ∈ Icc (zbar - R) (zbar + R) := by
      constructor <;> linarith [hv.1, hv.2, h2r₀R]
    have hbound := Rtau_curvature_bounds_by_coefficients
      τ ρ η γ zbar R hρ hη hwindowR v hvR
    rw [hmax]
    dsimp [Bglobal]
    nlinarith [hbound.2]
  have hBhat_nonneg : 0 ≤ RtauBplus τ ρ η γ zbar (2 * r₀) := by
    have hcenter : zbar ∈ Icc (zbar - 2 * r₀) (zbar + 2 * r₀) := by
      constructor <;> linarith
    have hcoeff := Rtau_curvature_bounds_by_coefficients
      τ ρ η γ zbar (2 * r₀) hρ hη hwindow₀ zbar hcenter
    have hmag : 0 ≤ RtauCurvatureMagnitude τ ρ η γ zbar :=
      abs_nonneg _
    nlinarith [hcoeff.2, hmag]
  have hBminus_le : ∀ r, 0 < r → r ≤ r₀ →
      RtauBminus τ ρ η γ zbar r ≤
        RtauBplus τ ρ η γ zbar (2 * r₀) := by
    intro r hr hrle
    have hwindowr : Icc (zbar - r) (zbar + r) ⊆ Ioo 0 1 := by
      intro u hu
      have hu₀ : u ∈ Icc (zbar - 2 * r₀) (zbar + 2 * r₀) := by
        constructor <;> linarith [hu.1, hu.2, hrle]
      exact hwindow₀ hu₀
    obtain ⟨u, v, hu, hv, hmin, hmax⟩ :=
      Rtau_curvature_coefficients_attained τ ρ η γ zbar r
        hρ hη hr.le hwindowr
    have hu₀ : u ∈ Icc (zbar - 2 * r₀) (zbar + 2 * r₀) := by
      constructor <;> linarith [hu.1, hu.2, hrle]
    have hbound := Rtau_curvature_bounds_by_coefficients
      τ ρ η γ zbar (2 * r₀) hρ hη hwindow₀ u hu₀
    rw [hmin]
    nlinarith [hbound.2]
  have hconcave₀ : ∀ u, |u - zbar| ≤ 2 * r₀ →
      deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) u < 0 := by
    intro u hu
    apply hconcave
    have hle : 2 * r₀ ≤ 2 * rC := by
      have : r₀ ≤ R := by linarith
      exact mul_le_mul_of_nonneg_left
        (this.trans hRleC) (by norm_num)
    exact le_trans hu hle
  have hTaylor₀ : ∀ r, 0 < r → r ≤ r₀ →
      ∀ z, zbar - r ≤ z → z ≤ zbar + r →
        RtauBminus τ ρ η γ zbar r * (z - zbar) ^ 2 ≤
          Rtau τ ρ η γ zbar - Rtau τ ρ η γ z := by
    intro r hr hrle z hzlo hzhi
    apply (hTaylor r hr (le_trans hrle (le_trans hr₀R (by linarith [hRleT])))
      z hzlo hzhi).1
  have hAbsorb :
      3 * r₀ * Gamma ρ γ 1 *
        RtauBplus τ ρ η γ zbar (2 * r₀) ≤
          simpleGhostLocalCdelta τ η ρ γ m₀ := by
    calc
      3 * r₀ * Gamma ρ γ 1 *
          RtauBplus τ ρ η γ zbar (2 * r₀) ≤
        3 * r₀ * Gamma ρ γ 1 * Bglobal :=
          mul_le_mul_of_nonneg_left hBhat_le
            (mul_nonneg (mul_nonneg (by norm_num) hr₀.le) hGammaOne.le)
      _ = (3 * Gamma ρ γ 1 * Bglobal) * r₀ := by ring
      _ ≤ (3 * Gamma ρ γ 1 * Bglobal) *
          (simpleGhostLocalCdelta τ η ρ γ m₀ /
            (3 * Gamma ρ γ 1 * Bglobal)) :=
          mul_le_mul_of_nonneg_left hr₀absorb
            (by positivity)
      _ = simpleGhostLocalCdelta τ η ρ γ m₀ := by
        have hden : 0 < 3 * Gamma ρ γ 1 * Bglobal := by positivity
        field_simp [ne_of_gt hden]
  exact ⟨r₀, hr₀, hleft₀, hright₀, hconcave₀, hTaylor₀,
    hBminus_le, hBhat_nonneg, hAbsorb⟩

/-- The manuscript's `3rs` geometric estimate, with the comparison
coordinate recovered from the actual ordered pair `(x,y)`. -/
theorem insideNeighborhood_pair_geometry
    (x y z zbar s r : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y)
    (hz : z = Real.sqrt (x * y))
    (hsEq : s = Real.log (y / x) / 2)
    (hz1 : z ≤ 1) (hs : 0 ≤ s) (hsr : s ≤ r)
    (hzbar : |z - zbar| ≤ r) :
    x ≤ z ∧ |x - z| ≤ s ∧
      (x - zbar) ^ 2 ≤ (z - zbar) ^ 2 + 3 * r * s := by
  have hends := comparisonPath_endpoints_of_positive_pair x y hx hy
  have hxform : x = z * Real.exp (-s) := by
    rw [hz, hsEq]
    simpa [comparisonPathX] using hends.1.symm
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact Real.sqrt_nonneg _
  have hxz : x ≤ z := by
    rw [hxform]
    have hexp : Real.exp (-s) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      z * Real.exp (-s) ≤ z * 1 := mul_le_mul_of_nonneg_left hexp hz0
      _ = z := by ring
  have hgeometry := insideNeighborhood_minimum_geometry
    x z zbar s r hz0 hz1 hs hsr hzbar hxform
  exact ⟨hxz, hgeometry.1, hgeometry.2⟩

/-- A fixed choice of the manuscript's local radius. Keeping the witness
stable permits applying the pointwise estimate to both coordinate orderings. -/
noncomputable def simpleGhostLocalRadius
    (τ ρ η γ m₀ zbar m₁ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) : ℝ :=
  Classical.choose (simpleGhost_absorbing_local_radius τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost)

theorem simpleGhostLocalRadius_spec
    (τ ρ η γ m₀ zbar m₁ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    let r₀ := simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
    0 < r₀ ∧ m₀ < zbar - 2 * r₀ ∧ zbar + 2 * r₀ < m₁ ∧
      (∀ u, |u - zbar| ≤ 2 * r₀ →
        deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) u < 0) ∧
      (∀ r, 0 < r → r ≤ r₀ →
        ∀ z, zbar - r ≤ z → z ≤ zbar + r →
          RtauBminus τ ρ η γ zbar r * (z - zbar) ^ 2 ≤
            Rtau τ ρ η γ zbar - Rtau τ ρ η γ z) ∧
      (∀ r, 0 < r → r ≤ r₀ →
        RtauBminus τ ρ η γ zbar r ≤
          RtauBplus τ ρ η γ zbar (2 * r₀)) ∧
      0 ≤ RtauBplus τ ρ η γ zbar (2 * r₀) ∧
      3 * r₀ * Gamma ρ γ 1 *
        RtauBplus τ ρ η γ zbar (2 * r₀) ≤
          simpleGhostLocalCdelta τ η ρ γ m₀ := by
  dsimp [simpleGhostLocalRadius]
  exact Classical.choose_spec (simpleGhost_absorbing_local_radius
    τ ρ η γ m₀ zbar m₁ hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost)

/-- The pointwise local quadratic speed estimate follows from the actual
planar ODE and Assumption 10.2. The only state restrictions in the conclusion
are the manuscript's ordered probability-box point and `N_r` conditions. -/
theorem planarODEOn_local_quadratic_speed_of_simpleGhost
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (p : ℝ → ℝ × ℝ) (a b : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 ≤ eps)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) p a b) :
    let r₀ := simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
    m₀ < zbar - 2 * r₀ ∧ zbar + 2 * r₀ < m₁ ∧
      ∀ r, 0 < r → r ≤ r₀ →
        ∀ t x y z s,
          t ∈ Icc a b →
          (p t).1 = x → (p t).2 = y →
          m₀ ≤ x → x ≤ y → y ≤ 1 →
          z = Real.sqrt (x * y) →
          s = Real.log (y / x) / 2 →
          0 ≤ s → s ≤ r → |z - zbar| ≤ r →
          S * diagonalAminus ρ γ zbar r *
              (eps + RtauBminus τ ρ η γ zbar r *
                (x - zbar) ^ 2) ≤
            deriv (fun u => min (p u).1 (p u).2) t := by
  dsimp only
  let r₀ := simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  obtain ⟨hr₀, hleft, hright, hconcave, hTaylor, hBminus,
      hBhat0, hAbsorb⟩ :=
    simpleGhostLocalRadius_spec τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  refine ⟨hleft, hright, ?_⟩
  intro r hr hr₀r t x y z s ht hfst hsnd hm₀x hxy hy1 hz hsEq hs hsr hzbar
  have hxpos : 0 < x := lt_of_lt_of_le hghost.m₀_pos hm₀x
  have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
  have hx1 : x ≤ 1 := hxy.trans hy1
  have hxyprod : x * y ≤ 1 := by
    calc
      x * y ≤ 1 * y := mul_le_mul_of_nonneg_right hx1 hypos.le
      _ = y := by ring
      _ ≤ 1 := hy1
  have hz1 : z ≤ 1 := by
    rw [hz]
    exact Real.sqrt_le_one.mpr hxyprod
  have hpair := insideNeighborhood_pair_geometry
    x y z zbar s r hxpos hypos hxy hz hsEq hz1 hs hsr hzbar
  have hzlo : zbar - r ≤ z := by
    have h := (abs_le.mp hzbar).1
    linarith
  have hzhi : z ≤ zbar + r := by
    have h := (abs_le.mp hzbar).2
    linarith
  have hTaylor' := hTaylor r hr hr₀r z hzlo hzhi
  have hGammaLoPos : 0 < Gamma ρ γ (zbar - r) := by
    unfold Gamma
    exact mul_pos (mul_pos hγ (Real.rpow_pos_of_pos hρ γ))
      (Real.rpow_pos_of_pos (by linarith [hleft, hr₀r, hghost.m₀_pos])
        (2 * γ))
  have hGammaOrder := Gamma_ordering_on_neighborhood
    ρ γ zbar r z hρ.le hγ.le
    (le_of_lt (by linarith [hleft, hr₀r, hghost.m₀_pos]))
    hzlo (by rw [hz]; exact Real.sqrt_nonneg _)
    hz1
  have hGammaZ : Gamma ρ γ z = Gamma ρ γ z := rfl
  have hGammaLo : Gamma ρ γ (zbar - r) = Gamma ρ γ (zbar - r) := rfl
  have hGammaOne : Gamma ρ γ 1 = Gamma ρ γ 1 := rfl
  have hAintervalLower : zbar - 2 * r ≤ x := by
    have htriangle : |x - zbar| ≤ |x - z| + |z - zbar| := by
      calc
        |x - zbar| = |(x - z) + (z - zbar)| := by congr 1 <;> ring
        _ ≤ |x - z| + |z - zbar| := abs_add_le _ _
    have habs : |x - zbar| ≤ 2 * r :=
      htriangle.trans (by nlinarith [hpair.2.1, hzbar])
    have h := (abs_le.mp habs).1
    linarith
  have hAintervalUpper : x ≤ zbar + r :=
    hpair.1.trans hzhi
  have hAminus := diagonalAminus_le_minimum_prefactor
    ρ γ zbar r x hGammaLoPos.le hAintervalLower hAintervalUpper
  have hwindow : Icc (zbar - r) (zbar + r) ⊆ Ioo 0 1 := by
    intro u hu
    constructor
    · have hleft' : m₀ < zbar - 2 * r := by linarith [hleft, hr₀r]
      have hlow : zbar - 2 * r < zbar - r := by linarith [hr]
      linarith [hghost.m₀_pos, hu.1]
    · have hright' : zbar + r < zbar + 2 * r₀ := by linarith [hr]
      linarith [hright, hr₀r, hghost.m₁_lt_one, hu.2]
  obtain ⟨u, v, hu, hv, hmin, hmax⟩ :=
    Rtau_curvature_coefficients_attained τ ρ η γ zbar r
      hρ hη hr.le hwindow
  have huNeg : deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) u < 0 := by
    apply hconcave u
    have huabs := (mem_Rtau_radius_window_iff zbar r u).1 hu
    have hrle : r ≤ r₀ := hr₀r
    have hle : r ≤ 2 * r₀ := by linarith
    rcases huabs with huabs | huabs
    · exact le_trans (le_of_lt huabs) hle
    · rw [huabs]
      exact hle
  have hmagpos : 0 < RtauCurvatureMagnitude τ ρ η γ u := by
    unfold RtauCurvatureMagnitude
    exact abs_pos.mpr (ne_of_lt huNeg)
  have hbminus : 0 < RtauBminus τ ρ η γ zbar r := by
    rw [hmin]
    nlinarith
  have hBminusLe := hBminus r hr hr₀r
  have hcDelta : simpleGhostLocalCdelta τ η ρ γ m₀ =
      simpleGhostLocalCdelta τ η ρ γ m₀ := rfl
  have hDelta : simpleGhostLocalCdelta τ η ρ γ m₀ * s ≤
      simpleGhostPairDelta τ ρ η γ zbar (x, y) :=
    simpleGhostPairDelta_ge_local_linear τ ρ η γ m₀ zbar x y s
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost.m₀_pos
      (le_of_lt (lt_trans hghost.m₀_lt_zbar
        (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)))
      hm₀x hxpos hxy hy1 hs hsEq
  have hspeed := planarODEOn_min_deriv_ge_local_quadratic_of_comparison
    S τ ρ η γ zbar eps r r₀ (RtauBminus τ ρ η γ zbar r)
      (RtauBplus τ ρ η γ zbar (2 * r₀))
      (simpleGhostLocalCdelta τ η ρ γ m₀)
      (Gamma ρ γ z) (Gamma ρ γ (zbar - r)) (Gamma ρ γ 1)
      a b p t x y z s
      hS heps htraj ht ⟨hfst, hsnd⟩ hxy hxpos
      (mul_pos hxpos hypos) hz rfl rfl rfl hpair.2.2
      hTaylor' hDelta hAminus hbminus.le hs
      hGammaLoPos.le hGammaOrder.1 hGammaOrder.2
      hBminusLe hBhat0 hr.le hr₀.le hr₀r hAbsorb
  exact hspeed

/-- Swapping the two coordinates preserves the exact planar ODE. This lets
the minimum-speed estimate use the ordered pair `(min p₁ p₂, max p₁ p₂)`
without restricting visits to one half of the state space. -/
theorem planarODEOn_swap
    (S τ ρ η γ C a b : ℝ) (p : ℝ → ℝ × ℝ)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ C p a b) :
    SatisfiesPlanarODEOn S τ ρ η γ C
      (fun t => ((p t).2, (p t).1)) a b := by
  intro t ht
  let swapL : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h := htraj t ht
  have hswap := swapL.hasFDerivAt.comp_hasDerivAt t h
  have hswap' :
      HasDerivAt (fun u => ((p u).2, (p u).1))
        (swapL (planarVectorField S τ ρ η γ C (p t).1 (p t).2)) t := by
    convert hswap using 1
    · funext u
      simp [swapL]
  simpa [SatisfiesPlanarODEOn, swapL, planarVectorField] using hswap'

/-- The pointwise local speed bound for the actual minimum path, with no
ordering restriction on the two coordinates. -/
theorem planarODEOn_min_local_quadratic_speed_of_simpleGhost
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (p : ℝ → ℝ × ℝ) (a b : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 ≤ eps)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) p a b) :
    let r₀ := simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
    m₀ < zbar - 2 * r₀ ∧ zbar + 2 * r₀ < m₁ ∧
      ∀ r, 0 < r → r ≤ r₀ →
        ∀ t x y z s,
          t ∈ Icc a b →
          min (p t).1 (p t).2 = x →
          max (p t).1 (p t).2 = y →
          m₀ ≤ x → y ≤ 1 → z = Real.sqrt (x * y) →
          s = |Real.log (y / x) / 2| →
          s ≤ r → |z - zbar| ≤ r →
          S * diagonalAminus ρ γ zbar r *
              (eps + RtauBminus τ ρ η γ zbar r *
                (x - zbar) ^ 2) ≤
            deriv (fun u => min (p u).1 (p u).2) t := by
  let r₀ := simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  let pswap := fun t => ((p t).2, (p t).1)
  have hswap := planarODEOn_swap S τ ρ η γ
    (Rtau τ ρ η γ zbar + eps) a b p htraj
  have hresult := planarODEOn_local_quadratic_speed_of_simpleGhost
    S τ ρ η γ m₀ zbar m₁ eps p a b
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost hS heps htraj
  have hresultSwap := planarODEOn_local_quadratic_speed_of_simpleGhost
    S τ ρ η γ m₀ zbar m₁ eps pswap a b
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost hS heps hswap
  rcases hresult with ⟨hleft, hright, hspeed⟩
  rcases hresultSwap with ⟨_, _, hspeedSwap⟩
  refine ⟨hleft, hright, ?_⟩
  intro r hr hr₀ t x y z s ht hmin hmax hm₀x hy1 hz hsEq hsr hzbar
  have hxpos : 0 < x := lt_of_lt_of_le hghost.m₀_pos hm₀x
  have hxy : x ≤ y := by
    rw [← hmin, ← hmax]
    exact min_le_max
  have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
  have hs : 0 ≤ s := by rw [hsEq]; exact abs_nonneg _
  by_cases horder : (p t).1 ≤ (p t).2
  · have hfst : (p t).1 = x := by
      rw [min_eq_left horder] at hmin
      exact hmin
    have hsnd : (p t).2 = y := by
      rw [max_eq_right horder] at hmax
      exact hmax
    have hsSigned : s = Real.log (y / x) / 2 := by
      have hratio : 1 ≤ y / x := (one_le_div hxpos).2 hxy
      have hlog : 0 ≤ Real.log (y / x) := Real.log_nonneg hratio
      rw [abs_of_nonneg (div_nonneg hlog (by norm_num))] at hsEq
      exact hsEq
    exact hspeed r hr hr₀ t x y z s ht hfst hsnd hm₀x hxy hy1
      hz hsSigned hs hsr hzbar
  · have hreverse : (p t).2 < (p t).1 := lt_of_not_ge horder
    have hswapFst : (pswap t).1 = x := by
      change (p t).2 = x
      rw [min_eq_right hreverse.le] at hmin
      exact hmin
    have hswapSnd : (pswap t).2 = y := by
      change (p t).1 = y
      rw [max_eq_left hreverse.le] at hmax
      exact hmax
    have hswapMin : min (pswap t).1 (pswap t).2 = x := by
      dsimp [pswap]
      rw [min_comm]
      exact hmin
    have hswapMax : max (pswap t).1 (pswap t).2 = y := by
      dsimp [pswap]
      rw [max_comm]
      exact hmax
    have hsSigned : s = Real.log (y / x) / 2 := by
      have hratio : 1 ≤ y / x := (one_le_div hxpos).2 hxy
      have hlog : 0 ≤ Real.log (y / x) := Real.log_nonneg hratio
      rw [abs_of_nonneg (div_nonneg hlog (by norm_num))] at hsEq
      exact hsEq
    have hminFun :
        (fun u => min (pswap u).1 (pswap u).2) =
          (fun u => min (p u).1 (p u).2) := by
      funext u
      dsimp [pswap]
      exact min_comm _ _
    have hspeed' := hspeedSwap r hr hr₀ t x y z s ht
      hswapFst hswapSnd hm₀x hxy hy1 hz hsSigned hs hsr hzbar
    rw [hminFun] at hspeed'
    exact hspeed'

/-- Clamp time to the trajectory interval, then sort the two coordinates.
This globally continuous extension makes the full inside-window visit set
measurable without imposing connectedness on its time components. -/
noncomputable def planarClampedSortedState
    (p : ℝ → ℝ × ℝ) (a b t : ℝ) : ℝ × ℝ :=
  let q := p (max a (min b t))
  (min q.1 q.2, max q.1 q.2)

/-- The complete, potentially disconnected set of inside-`N_r` visit times.
On the trajectory interval the clamped sorted state is exactly
`(min p₁ p₂, max p₁ p₂)`. -/
noncomputable def planarInsideNeighborhoodVisitSet
    (p : ℝ → ℝ × ℝ) (a b m₀ zbar r : ℝ) : Set ℝ :=
  Ioo a b ∩
    (fun t => simpleGhostPairDiagonal (planarClampedSortedState p a b t)) ⁻¹'
      Icc (zbar - r) (zbar + r) ∩
    (fun t => simpleGhostPairAsymmetry m₀
      (planarClampedSortedState p a b t)) ⁻¹' Icc 0 r

theorem planarInsideNeighborhoodVisitSet_measurable
    (S τ ρ η γ C m₀ a b zbar r : ℝ)
    (p : ℝ → ℝ × ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hm₀ : 0 < m₀)
    (hab : a ≤ b)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ C p a b) :
    MeasurableSet (planarInsideNeighborhoodVisitSet p a b m₀ zbar r) := by
  have hpcont : ContinuousOn p (Icc a b) := by
    intro t ht
    exact (htraj t ht).continuousAt.continuousWithinAt
  have hclamp : Continuous (fun t : ℝ => max a (min b t)) := by
    fun_prop
  have hclampMaps : Set.MapsTo (fun t : ℝ => max a (min b t))
      Set.univ (Icc a b) := by
    intro t _
    constructor
    · exact le_max_left _ _
    · apply max_le
      · exact hab
      · exact min_le_left _ _
  have hpclamped : Continuous (fun t => p (max a (min b t))) := by
    apply continuousOn_univ.mp
    exact hpcont.comp hclamp.continuousOn hclampMaps
  have hsorted : Continuous (planarClampedSortedState p a b) := by
    change Continuous (fun t =>
      (min (p (max a (min b t))).1 (p (max a (min b t))).2,
       max (p (max a (min b t))).1 (p (max a (min b t))).2))
    have hfst := continuous_fst.comp hpclamped
    have hsnd := continuous_snd.comp hpclamped
    exact (hfst.min hsnd).prodMk (hfst.max hsnd)
  have hzcont : Continuous
      (fun t => simpleGhostPairDiagonal (planarClampedSortedState p a b t)) :=
    simpleGhostPairDiagonal_continuous.comp hsorted
  have hasymcont : Continuous
      (fun t => simpleGhostPairAsymmetry m₀
        (planarClampedSortedState p a b t)) :=
    (simpleGhostPairAsymmetry_continuous m₀ hm₀).comp hsorted
  rw [planarInsideNeighborhoodVisitSet]
  exact (measurableSet_Ioo.inter
      (isClosed_Icc.measurableSet.preimage hzcont.measurable)).inter
      (isClosed_Icc.measurableSet.preimage hasymcont.measurable)

/-- Positivity of the exact manuscript prefactor `A_r^-` on its stated
interior radius window. -/
theorem diagonalAminus_pos
    (ρ γ zbar r : ℝ)
    (hρ : 0 < ρ) (hγ : 0 < γ) (hr : 0 < r)
    (hleft : 0 < zbar - 2 * r)
    (hright : zbar + r < 1) :
    0 < diagonalAminus ρ γ zbar r := by
  have hGamma : 0 < Gamma ρ γ (zbar - r) := by
    unfold Gamma
    exact mul_pos (mul_pos hγ (Real.rpow_pos_of_pos hρ γ))
      (Real.rpow_pos_of_pos (by linarith [hleft, hr]) (2 * γ))
  let f : ℝ → ℝ := fun u => u * (1 - u) ^ 2
  have hnonempty : (Icc (zbar - 2 * r) (zbar + r)).Nonempty :=
    ⟨zbar, ⟨by linarith [hr], by linarith [hr]⟩⟩
  have hcont : ContinuousOn f (Icc (zbar - 2 * r) (zbar + r)) := by
    dsimp [f]
    fun_prop
  have hpos : ∀ u ∈ Icc (zbar - 2 * r) (zbar + r), 0 < f u := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hleft hu.1
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 hright
    dsimp [f]
    positivity
  have hinf : 0 < sInf
      (f '' Icc (zbar - 2 * r) (zbar + r)) :=
    compact_positive_sInf_image isCompact_Icc hnonempty hcont hpos
  rw [diagonalAminus]
  exact mul_pos hGamma hinf

/-- The full, potentially disconnected `N_r` visit-time set for the actual
planar minimum path obeys the manuscript's quadratic occupation-time bound.
The invariant-region and pre-passage conditions are explicit hypotheses;
no global ODE invariance or existence claim is made here. -/
theorem planarODEOn_inside_neighborhood_occupation_bound
    (S τ ρ η γ m₀ zbar m₁ eps r : ℝ)
    (p : ℝ → ℝ × ℝ) (a b : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 < eps)
    (hab : a ≤ b)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) p a b)
    (hbox : ∀ t ∈ Icc a b,
      (p t).1 ∈ Icc m₀ 1 ∧ (p t).2 ∈ Icc m₀ 1)
    (hpre : ∀ t ∈ Icc a b, min (p t).1 (p t).2 ≤ m₁)
    (hr : 0 < r)
    (hrle : r ≤ simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) :
    MeasureTheory.volume.real
      (planarInsideNeighborhoodVisitSet p a b m₀ zbar r) ≤
      Real.pi /
        (S * diagonalAminus ρ γ zbar r *
          Real.sqrt (RtauBminus τ ρ η γ zbar r * eps)) := by
  let E := planarInsideNeighborhoodVisitSet p a b m₀ zbar r
  let q := fun t => min (p t).1 (p t).2
  let c := S * diagonalAminus ρ γ zbar r
  let beta := RtauBminus τ ρ η γ zbar r
  have hm₀1 : m₀ ≤ 1 :=
    le_of_lt (lt_trans hghost.m₀_lt_zbar
      (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one))
  have hbox' : ∀ t ∈ Icc a b,
      p t ∈ Icc m₀ 1 ×ˢ Icc m₀ 1 := by
    intro t ht
    exact ⟨hbox t ht |>.1, hbox t ht |>.2⟩
  have hqac : AbsolutelyContinuousOnInterval q a b := by
    dsimp [q]
    exact planarODEOn_min_absolutelyContinuous
      S τ ρ η γ (Rtau τ ρ η γ zbar + eps) m₀ a b p
      hρ hη hghost.m₀_pos hm₀1 hab htraj hbox'
  have hqmono : MonotoneOn q (Icc a b) := by
    dsimp [q]
    exact planarODEOn_min_monotoneOn
      S τ ρ η γ m₀ zbar m₁ eps a b p hS hτ hτ1 hρ hρ1.le
      hη hη1 hγ hγ1 hghost heps.le htraj
      (by
        intro t ht
        exact ⟨(hbox t ht).1.1, (hbox t ht).1.2,
          (hbox t ht).2.1, (hbox t ht).2.2⟩)
  have hEmeas :
      MeasurableSet E :=
    planarInsideNeighborhoodVisitSet_measurable
      S τ ρ η γ (Rtau τ ρ η γ zbar + eps) m₀ a b zbar r
      p hρ hη hghost.m₀_pos hab htraj
  have hEsub : E ⊆ Ioo a b := by
    intro t ht
    exact ht.1.1
  have hrad := simpleGhostLocalRadius_spec τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  rcases hrad with ⟨hr₀, hleft, hright, hconcave, hTaylor,
    hBminus, hBhat0, hAbsorb⟩
  have hleftR : 0 < zbar - 2 * r := by
    have hrle₀ : r ≤ simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
        hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost := hrle
    have hradLower : m₀ < zbar - 2 *
        simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
          hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost := hleft
    have hle : zbar - 2 *
        simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
          hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost ≤ zbar - 2 * r :=
      by nlinarith
    exact lt_trans hghost.m₀_pos (lt_of_lt_of_le hradLower hle)
  have hrightR : zbar + r < 1 := by
    have hle : r <
        2 * simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
          hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost := by
      nlinarith [hr, hrle]
    have hupper : zbar + 2 *
        simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
          hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost < m₁ := hright
    exact lt_trans (by linarith) hghost.m₁_lt_one
  have hApos : 0 < diagonalAminus ρ γ zbar r :=
    diagonalAminus_pos ρ γ zbar r hρ hγ hr hleftR hrightR
  have hwindow : Icc (zbar - r) (zbar + r) ⊆ Ioo 0 1 := by
    intro u hu
    constructor
    · have hleft' : 0 < zbar - r := by linarith [hleftR, hr]
      exact lt_of_lt_of_le hleft' hu.1
    · exact lt_of_le_of_lt hu.2 hrightR
  obtain ⟨u, v, hu, hv, hmin, hmax⟩ :=
    Rtau_curvature_coefficients_attained τ ρ η γ zbar r
      hρ hη hr.le hwindow
  have huNeg : deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) u < 0 := by
    apply hconcave u
    have huabs := (mem_Rtau_radius_window_iff zbar r u).1 hu
    have huabs' : |u - zbar| ≤ r := by
      rcases huabs with hlt | heq
      · exact le_of_lt hlt
      · exact le_of_eq heq
    have hle : r ≤ 2 *
        simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
          hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost := by linarith [hrle]
    exact le_trans huabs' hle
  have hbeta : 0 < beta := by
    dsimp [beta]
    rw [hmin]
    unfold RtauCurvatureMagnitude
    have hmag := abs_pos.mpr (ne_of_lt huNeg)
    nlinarith
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos hS hApos
  have hspeed : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ E → c * (eps + beta * (q t - zbar) ^ 2) ≤ deriv q t := by
    filter_upwards [] with t
    intro htE
    have ht : t ∈ Ioo a b := hEsub htE
    have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hclamp : max a (min b t) = t := by
      rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
    let x := min (p t).1 (p t).2
    let y := max (p t).1 (p t).2
    let state := planarClampedSortedState p a b t
    have hstate : state = (x, y) := by
      simp [state, planarClampedSortedState, hclamp, x, y]
    have hx : m₀ ≤ x := by
      dsimp [x]
      exact le_min (hbox t htIcc).1.1 (hbox t htIcc).2.1
    have hxpos : 0 < x := lt_of_lt_of_le hghost.m₀_pos hx
    have hy : y ≤ 1 := by
      dsimp [y]
      exact max_le (hbox t htIcc).1.2 (hbox t htIcc).2.2
    have hxy : x ≤ y := by
      dsimp [x, y]
      exact min_le_max
    have hminUpper : x ≤ m₁ := by
      dsimp [x]
      exact hpre t htIcc
    have hcompact :
        state ∈ simpleGhostCompactStateSet m₀ m₁ := by
      rw [hstate]
      constructor
      · exact ⟨⟨hx, hminUpper⟩, ⟨le_trans hx hxy, hy⟩⟩
      · exact hxy
    rcases htE with ⟨⟨htOpen, hZmember⟩, hSMember⟩
    change (fun u => simpleGhostPairDiagonal
      (planarClampedSortedState p a b u)) t ∈
        Icc (zbar - r) (zbar + r) at hZmember
    change (fun u => simpleGhostPairAsymmetry m₀
      (planarClampedSortedState p a b u)) t ∈ Icc 0 r at hSMember
    have hZ : simpleGhostPairDiagonal state ∈ Icc (zbar - r) (zbar + r) := by
      simpa [state] using hZmember
    have hzm :
        simpleGhostPairDiagonal state =
          Real.sqrt (x * y) := by
      rw [hstate]
      dsimp [simpleGhostPairDiagonal, x, y]
    have hsAsym := simpleGhostPairAsymmetry_eq_log_ratio
      m₀ m₁ state hghost.m₀_pos hcompact
    have hsBounds : simpleGhostPairAsymmetry m₀ state ∈ Icc 0 r := by
      simpa [state, hclamp] using hSMember
    have hsFormula : simpleGhostPairAsymmetry m₀ state =
        Real.log (y / x) / 2 := by
      simpa [hstate] using hsAsym
    have hs : 0 ≤ Real.log (y / x) / 2 := by
      rw [← hsFormula]
      exact hsBounds.1
    have hsr : Real.log (y / x) / 2 ≤ r := by
      rw [← hsFormula]
      exact hsBounds.2
    have hzbar : |Real.sqrt (x * y) - zbar| ≤ r := by
      have hZin : Real.sqrt (x * y) ∈ Icc (zbar - r) (zbar + r) := by
        simpa [hzm] using hZ
      apply (abs_le).2
      constructor <;> linarith [hZin.1, hZin.2]
    have hlocal := planarODEOn_min_local_quadratic_speed_of_simpleGhost
      S τ ρ η γ m₀ zbar m₁ eps p a b
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost hS
      (le_of_lt heps) htraj
    rcases hlocal with ⟨_, _, hpoint⟩
    have hspeedPoint := hpoint r hr hrle t x y
      (Real.sqrt (x * y)) (Real.log (y / x) / 2)
      htIcc rfl rfl hx hy rfl (abs_of_nonneg hs).symm hsr hzbar
    simpa [c, beta, q, x] using hspeedPoint
  have hbound := quadratic_occupation_time_bound q a b E c eps beta zbar
    hab hc heps hbeta hqac hqmono hEmeas hEsub hspeed
  simpa [c, beta, q] using hbound

#print axioms simpleGhostPairDelta_ge_local_linear
#print axioms planarODEOn_min_deriv_ge_local_quadratic_of_pair_comparison
#print axioms Gamma_mono_on_nonneg
#print axioms insideNeighborhood_pair_geometry
#print axioms simpleGhostLocalCdelta_pos
#print axioms simpleGhost_absorbing_local_radius
#print axioms simpleGhostLocalRadius_spec
#print axioms planarODEOn_local_quadratic_speed_of_simpleGhost
#print axioms planarODEOn_swap
#print axioms planarODEOn_min_local_quadratic_speed_of_simpleGhost
#print axioms planarInsideNeighborhoodVisitSet_measurable
#print axioms diagonalAminus_pos
/-- A passage-time radius that also ensures the manuscript's compact
separated set is nonempty, as required for `Delta_min(r)`. -/
noncomputable def simpleGhostPassageRadius
    (τ ρ η γ m₀ zbar m₁ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) : ℝ :=
  min (simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost)
    (min ((zbar - m₀) / 2) (Real.log (1 / m₀) / 4))

theorem simpleGhostPassageRadius_spec
    (τ ρ η γ m₀ zbar m₁ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    0 < simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
        hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost ∧
      simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
        hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost ≤
        simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
          hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost ∧
      simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
        hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost < zbar - m₀ ∧
      simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
        hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost ≤
        Real.log (1 / m₀) / 2 := by
  let rL := simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  have hrL : 0 < rL := by
    have h := simpleGhostLocalRadius_spec τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
    exact h.1
  have hm₀z : 0 < zbar - m₀ := by linarith [hghost.m₀_lt_zbar]
  have hm₀1 : m₀ < 1 :=
    lt_trans hghost.m₀_lt_zbar
      (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)
  have hratio : 1 < 1 / m₀ := (one_lt_div hghost.m₀_pos).2 hm₀1
  have hlog : 0 < Real.log (1 / m₀) := Real.log_pos hratio
  have hhalf : 0 < (zbar - m₀) / 2 := by positivity
  have hquarter : 0 < Real.log (1 / m₀) / 4 := by positivity
  have hpos : 0 < min rL (min ((zbar - m₀) / 2)
      (Real.log (1 / m₀) / 4)) := lt_min hrL (lt_min hhalf hquarter)
  have hleL : min rL (min ((zbar - m₀) / 2)
      (Real.log (1 / m₀) / 4)) ≤ rL := min_le_left _ _
  have hleHalf : min rL (min ((zbar - m₀) / 2)
      (Real.log (1 / m₀) / 4)) ≤ (zbar - m₀) / 2 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hleQuarter : min rL (min ((zbar - m₀) / 2)
      (Real.log (1 / m₀) / 4)) ≤ Real.log (1 / m₀) / 4 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  constructor
  · simpa [simpleGhostPassageRadius, rL] using hpos
  constructor
  · simpa [simpleGhostPassageRadius, rL] using hleL
  constructor
  · have : min rL (min ((zbar - m₀) / 2)
        (Real.log (1 / m₀) / 4)) < zbar - m₀ := by linarith
    simpa [simpleGhostPassageRadius, rL] using this
  · have : min rL (min ((zbar - m₀) / 2)
        (Real.log (1 / m₀) / 4)) ≤ Real.log (1 / m₀) / 2 := by linarith
    simpa [simpleGhostPassageRadius, rL] using this

/-- The complete set of times in the trajectory interval outside the
manuscript neighbourhood; it includes both off-diagonal and off-centre
visits. -/
noncomputable def planarOutsideNeighborhoodVisitSet
    (p : ℝ → ℝ × ℝ) (a b m₀ zbar r : ℝ) : Set ℝ :=
  Ioo a b \ planarInsideNeighborhoodVisitSet p a b m₀ zbar r

theorem planarOutsideNeighborhoodVisitSet_measurable
    (S τ ρ η γ C m₀ a b zbar r : ℝ)
    (p : ℝ → ℝ × ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hm₀ : 0 < m₀) (hab : a ≤ b)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ C p a b) :
    MeasurableSet (planarOutsideNeighborhoodVisitSet p a b m₀ zbar r) := by
  unfold planarOutsideNeighborhoodVisitSet
  exact measurableSet_Ioo.diff
    (planarInsideNeighborhoodVisitSet_measurable
      S τ ρ η γ C m₀ a b zbar r p hρ hη hm₀ hab htraj)

/-- Uniform lower speed on an arbitrary measurable visit set bounds its
measure by the total available increase divided by that speed. -/
theorem measurable_occupation_time_le_of_uniform_speed
    (q : ℝ → ℝ) (a b m₀ m₁ c : ℝ) (E : Set ℝ)
    (hab : a ≤ b) (hc : 0 < c)
    (hqac : AbsolutelyContinuousOnInterval q a b)
    (hqmono : MonotoneOn q (Icc a b))
    (hEmeas : MeasurableSet E) (hEsub : E ⊆ Ioo a b)
    (hqleft : m₀ ≤ q a) (hqright : q b ≤ m₁)
    (hspeed : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ E → c ≤ deriv q t) :
    MeasureTheory.volume.real E ≤ (m₁ - m₀) / c := by
  let qscaled : ℝ → ℝ := fun t => c⁻¹ * q t
  have hscaledAC : AbsolutelyContinuousOnInterval qscaled a b := by
    dsimp [qscaled]
    exact hqac.const_mul c⁻¹
  have hscaledMono : MonotoneOn qscaled (Icc a b) := by
    intro x hx y hy hxy
    dsimp [qscaled]
    exact mul_le_mul_of_nonneg_left
      (hqmono hx hy hxy) (inv_nonneg.mpr hc.le)
  have hFlip : LipschitzOnWith 1 (fun x : ℝ => x)
      (Icc (qscaled a) (qscaled b)) :=
    LipschitzOnWith.of_dist_le_mul (by
      intro x hx y hy
      simp)
  have hFder : ∀ x, HasDerivAt (fun y : ℝ => y) 1 x :=
    fun x => hasDerivAt_id x
  have hscaledSpeed : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ E → 1 ≤ deriv qscaled t := by
    filter_upwards [hqac.ae_differentiableAt, hspeed] with t htdiff hlow
    intro htE
    have htU : t ∈ uIcc a b := by
      rw [uIcc_of_le hab]
      exact Ioo_subset_Icc_self (hEsub htE)
    have hqhas := (htdiff htU).hasDerivAt
    have hscaled := hqhas.const_mul c⁻¹
    have hderiv : deriv qscaled t = c⁻¹ * deriv q t := by
      change deriv (fun u => c⁻¹ * q u) t = c⁻¹ * deriv q t
      exact hscaled.deriv
    rw [hderiv]
    calc
      1 ≤ deriv q t / c := by
        apply (le_div_iff₀ hc).2
        simpa using hlow htE
      _ = c⁻¹ * deriv q t := by ring
  have hscaledSpeed' : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ E → 1 ≤ 1 * deriv qscaled t := by
    filter_upwards [hscaledSpeed] with t hs ht
    simpa using hs ht
  have hocc := measurable_occupation_time_le_of_potential
    qscaled (fun x : ℝ => x) (fun _ : ℝ => 1) a b E 1
    hab hscaledAC hscaledMono hEmeas hEsub
    hFlip (fun x _ => hasDerivAt_id x)
    (fun _ _ => by norm_num) hscaledSpeed'
  have hleft : c⁻¹ * m₀ ≤ qscaled a := by
    dsimp [qscaled]
    exact mul_le_mul_of_nonneg_left hqleft (inv_nonneg.mpr hc.le)
  have hright : qscaled b ≤ c⁻¹ * m₁ := by
    dsimp [qscaled]
    exact mul_le_mul_of_nonneg_left hqright (inv_nonneg.mpr hc.le)
  have htotal :
      qscaled b - qscaled a ≤ (m₁ - m₀) / c := by
    calc
      qscaled b - qscaled a ≤ c⁻¹ * m₁ - c⁻¹ * m₀ :=
        sub_le_sub hright hleft
      _ = (m₁ - m₀) / c := by field_simp [hc.ne']
  exact hocc.trans htotal

/-- The off-diagonal comparison is nonnegative on the ordered compact
probability state set, including the diagonal. -/
theorem simpleGhostPairDelta_nonneg_on_compact
    (τ ρ η γ m₀ m₁ zbar : ℝ) (p : ℝ × ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hp : p ∈ simpleGhostCompactStateSet m₀ m₁) :
    0 ≤ simpleGhostPairDelta τ ρ η γ zbar p := by
  have hm₀1 : m₀ ≤ 1 :=
    le_of_lt (lt_trans hghost.m₀_lt_zbar
      (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one))
  have hb := simpleGhostPair_bounds m₀ m₁ p hp
  have hsEq := simpleGhostPairAsymmetry_eq_log_ratio
    m₀ m₁ p hghost.m₀_pos hp
  have hratio : 1 ≤ p.2 / p.1 :=
    (one_le_div (lt_of_lt_of_le hghost.m₀_pos hb.1)).2 hb.2.2.1
  have hs : 0 ≤ Real.log (p.2 / p.1) / 2 :=
    div_nonneg (Real.log_nonneg hratio) (by norm_num)
  have hcmp := simpleGhostPairDelta_ge_local_linear
    τ ρ η γ m₀ zbar p.1 p.2 (Real.log (p.2 / p.1) / 2)
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost.m₀_pos hm₀1
    hb.1 (lt_of_lt_of_le hghost.m₀_pos hb.1)
    hb.2.2.1 hb.2.2.2 hs rfl
  have hτη : τ * η ≤ 1 / 2 := by
    calc
      τ * η ≤ τ * 1 := mul_le_mul_of_nonneg_left hη1 hτ
      _ = τ := by ring
      _ ≤ 1 / 2 := hτ1
  have hm₀sq : m₀ ^ 2 ≤ 1 := by
    have hm₀1lt : m₀ < 1 :=
      lt_trans hghost.m₀_lt_zbar
        (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)
    nlinarith [mul_nonneg (sub_nonneg.mpr hm₀1lt.le)
      (by linarith [hghost.m₀_pos] : 0 ≤ 1 + m₀)]
  have hLpos : 0 < powerWeightLIntervalInf γ
      (ρ * m₀ ^ 2) (1 - (1 - ρ) * m₀ ^ 2) := by
    apply powerWeightLIntervalInf_pos γ
    · exact hγ
    · exact hγ1
    · exact mul_pos hρ (sq_pos_of_pos hghost.m₀_pos)
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - ρ) (sq_nonneg m₀)]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ ρ) (sq_nonneg m₀),
        mul_nonneg (by linarith : 0 ≤ 1 - ρ) (sq_nonneg m₀), hm₀sq]
  have hcdelta : 0 ≤ simpleGhostLocalCdelta τ η ρ γ m₀ := by
    unfold simpleGhostLocalCdelta
    exact mul_nonneg
      (mul_nonneg (by linarith [hτη]) hghost.m₀_pos.le)
      hLpos.le
  exact le_trans (mul_nonneg hcdelta hs) hcmp

/-- Pointwise speed outside `N_r`, with the exact manuscript coefficient
`S m₀ (1-m₁)^2 min{d(r), Delta_min(r)}`. -/
theorem planarODEOn_min_deriv_ge_outside_speed
    (S τ ρ η γ m₀ zbar m₁ eps r : ℝ)
    (p : ℝ → ℝ × ℝ) (a b t x y z s : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 ≤ eps)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) p a b)
    (ht : t ∈ Icc a b)
    (hminxy : min (p t).1 (p t).2 = x)
    (hmaxxy : max (p t).1 (p t).2 = y)
    (hm₀x : m₀ ≤ x) (hx₁ : x ≤ m₁)
    (hxy : x ≤ y) (hy₁ : y ≤ 1)
    (hz : z = Real.sqrt (x * y))
    (hs : s = Real.log (y / x) / 2)
    (hout : r ≤ |z - zbar| ∨ r ≤ s)
    (hr : 0 < r) (hrleft : r < zbar - m₀)
    (hrmax : r ≤ Real.log (1 / m₀) / 2) :
    S * m₀ * (1 - m₁) ^ 2 *
        min (simpleGhostD τ ρ η γ m₀ m₁ zbar r)
          (simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r) ≤
      deriv (fun u => min (p u).1 (p u).2) t := by
  have hxpos : 0 < x := lt_of_lt_of_le hghost.m₀_pos hm₀x
  have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
  have hxypos : 0 < x * y := mul_pos hxpos hypos
  have hcompact : (x, y) ∈ simpleGhostCompactStateSet m₀ m₁ := by
    change ((x ∈ Icc m₀ m₁ ∧ y ∈ Icc m₀ 1) ∧ x ≤ y)
    exact ⟨⟨⟨hm₀x, hx₁⟩, ⟨hm₀x.trans hxy, hy₁⟩⟩, hxy⟩
  have hzBounds := simpleGhostPairDiagonal_bounds m₀ m₁
    hghost.m₀_pos hghost.m₁_lt_one (x, y) hcompact
  have hzrange : m₀ ≤ z ∧ z < 1 := by
    simpa [simpleGhostPairDiagonal, hz] using hzBounds
  have hD0nonneg :
      0 ≤ simpleGhostD0 τ ρ η γ zbar z := by
    have hgap : 0 ≤ Rtau τ ρ η γ zbar - Rtau τ ρ η γ z := by
      by_cases hroot : z = zbar
      · simp [hroot]
      · exact sub_nonneg.mpr (hghost.strict_max z hzrange.1 hzrange.2.le hroot).le
    unfold simpleGhostD0
    exact mul_nonneg (le_of_lt (by
      unfold Gamma
      exact mul_pos (mul_pos hγ (Real.rpow_pos_of_pos hρ γ))
        (Real.rpow_pos_of_pos (lt_of_lt_of_le hghost.m₀_pos hzrange.1) _))) hgap
  have hGammaPos : 0 < Gamma ρ γ z := by
    unfold Gamma
    exact mul_pos (mul_pos hγ (Real.rpow_pos_of_pos hρ γ))
      (Real.rpow_pos_of_pos (lt_of_lt_of_le hghost.m₀_pos hzrange.1) _)
  have hdpos := simpleGhostD_pos τ ρ η γ m₀ m₁ zbar r
    hρ hη hγ hghost hr hrleft
  have hdminpos := simpleGhostDeltaMin_pos τ ρ η γ m₀ m₁ zbar r
    hτ hτ1 hρ (by linarith [hρ1]) hη hη1 hγ hγ1 hghost hr hrmax
  have hDeltaNonneg :=
    simpleGhostPairDelta_nonneg_on_compact τ ρ η γ m₀ m₁ zbar
      (x, y) hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost hcompact
  have hweighted :
      x * modelIncentive τ ρ η γ
          (Rtau τ ρ η γ zbar + eps) x y =
        simpleGhostPairDelta τ ρ η γ zbar (x, y) +
          simpleGhostD0 τ ρ η γ zbar z + eps * Gamma ρ γ z := by
    have hpert := modelIncentive_weighted_perturbation
      τ ρ η γ (Rtau τ ρ η γ zbar) eps x y hxypos
    have hpert' :
        x * modelIncentive τ ρ η γ
            (Rtau τ ρ η γ zbar + eps) x y =
          x * modelIncentive τ ρ η γ (Rtau τ ρ η γ zbar) x y +
            eps * Gamma ρ γ z := by
      simpa [hz] using hpert
    have hbase :
        x * modelIncentive τ ρ η γ (Rtau τ ρ η γ zbar) x y =
          simpleGhostPairDelta τ ρ η γ zbar (x, y) +
            diagonalDirection τ ρ η γ (Rtau τ ρ η γ zbar) z := by
      dsimp [simpleGhostPairDelta, simpleGhostPairDiagonal]
      rw [← hz]
      ring
    have hdiag :
        diagonalDirection τ ρ η γ (Rtau τ ρ η γ zbar) z =
          simpleGhostD0 τ ρ η γ zbar z := by
      simp [diagonalDirection, simpleGhostD0]
    rw [hpert', hbase, hdiag]
  have hbracket :
      min (simpleGhostD τ ρ η γ m₀ m₁ zbar r)
          (simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r) ≤
        x * modelIncentive τ ρ η γ
          (Rtau τ ρ η γ zbar + eps) x y := by
    have hepsGamma : 0 ≤ eps * Gamma ρ γ z :=
      mul_nonneg heps hGammaPos.le
    rcases hout with hZout | hsout
    · have hOff :
          (x, y) ∈ simpleGhostOffDiagonalSet m₀ m₁ zbar r := by
        exact ⟨hcompact, by simpa [simpleGhostPairDiagonal, hz] using hZout⟩
      have hD := simpleGhostD_lower_bound τ ρ η γ m₀ m₁ zbar r
        hρ hη hγ hghost hr hrleft (x, y) hOff
      have hpairZ : simpleGhostPairDiagonal (x, y) = z := by
        simpa [simpleGhostPairDiagonal, hz]
      rw [hpairZ] at hD
      rw [hweighted]
      have hfloor : min (simpleGhostD τ ρ η γ m₀ m₁ zbar r)
          (simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r) ≤
          simpleGhostD τ ρ η γ m₀ m₁ zbar r := min_le_left _ _
      nlinarith [hD, hDeltaNonneg]
    · have hSep :
          (x, y) ∈ simpleGhostSeparatedSet m₀ m₁ r := by
        refine ⟨hcompact, ?_⟩
        have hsAsym := simpleGhostPairAsymmetry_eq_log_ratio
          m₀ m₁ (x, y) hghost.m₀_pos hcompact
        change r ≤ simpleGhostPairAsymmetry m₀ (x, y)
        rw [hsAsym, ← hs]
        exact hsout
      have hDeltaMin := simpleGhostDeltaMin_le_pairDelta
        τ ρ η γ m₀ m₁ zbar r (x, y)
        hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost hSep
      rw [hweighted]
      have hfloor : min (simpleGhostD τ ρ η γ m₀ m₁ zbar r)
          (simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r) ≤
          simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r := min_le_right _ _
      nlinarith [hD0nonneg]
  have hpref : m₀ * (1 - m₁) ^ 2 ≤ x * (1 - x) ^ 2 := by
    have hxle1 : x ≤ 1 := le_trans hx₁ hghost.m₁_lt_one.le
    have hsq : (1 - m₁) ^ 2 ≤ (1 - x) ^ 2 := by
      have hprod : 0 ≤ (m₁ - x) * (2 - x - m₁) :=
        mul_nonneg (sub_nonneg.mpr hx₁) (by nlinarith [hxle1, hghost.m₁_lt_one.le])
      nlinarith [hprod]
    calc
      m₀ * (1 - m₁) ^ 2 ≤ x * (1 - m₁) ^ 2 :=
        mul_le_mul_of_nonneg_right hm₀x (sq_nonneg _)
      _ ≤ x * (1 - x) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hxpos.le
  have hfloorNonneg :
      0 ≤ min (simpleGhostD τ ρ η γ m₀ m₁ zbar r)
        (simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r) :=
    le_of_lt (lt_min hdpos hdminpos)
  have hfactor :
      0 ≤ S * x * (1 - x) ^ 2 :=
    mul_nonneg (mul_nonneg hS.le hxpos.le) (sq_nonneg _)
  have hspeed :
      S * m₀ * (1 - m₁) ^ 2 *
          min (simpleGhostD τ ρ η γ m₀ m₁ zbar r)
            (simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r) ≤
        S * x * (1 - x) ^ 2 *
          (x * modelIncentive τ ρ η γ
            (Rtau τ ρ η γ zbar + eps) x y) := by
    calc
      S * m₀ * (1 - m₁) ^ 2 * min
          (simpleGhostD τ ρ η γ m₀ m₁ zbar r)
          (simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r) ≤
        S * x * (1 - x) ^ 2 * min
          (simpleGhostD τ ρ η γ m₀ m₁ zbar r)
          (simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r) := by
          nlinarith [mul_le_mul_of_nonneg_left hpref
            (mul_nonneg hS.le hfloorNonneg)]
      _ ≤ S * x * (1 - x) ^ 2 *
          (x * modelIncentive τ ρ η γ
            (Rtau τ ρ η γ zbar + eps) x y) :=
        mul_le_mul_of_nonneg_left hbracket hfactor
  have hmin := planarODEOn_min_hasDerivAt S τ ρ η γ
    (Rtau τ ρ η γ zbar + eps) p a b t htraj ht
  have hderiv :
      deriv (fun u => min (p u).1 (p u).2) t =
        (planarVectorField S τ ρ η γ
          (Rtau τ ρ η γ zbar + eps) x y).1 := by
    rw [hmin.deriv]
    by_cases hor : (p t).1 ≤ (p t).2
    · have hp₁ : (p t).1 = x := by
        simpa [min_eq_left hor] using hminxy
      have hp₂ : (p t).2 = y := by
        simpa [max_eq_right hor] using hmaxxy
      rw [if_pos hor, hp₁, hp₂]
    · have hle : (p t).2 ≤ (p t).1 := le_of_not_ge hor
      have hp₂ : (p t).2 = x := by
        simpa [min_eq_right hle] using hminxy
      have hp₁ : (p t).1 = y := by
        simpa [max_eq_left hle] using hmaxxy
      rw [if_neg hor, hp₁, hp₂]
      rfl
  calc
    S * m₀ * (1 - m₁) ^ 2 *
        min (simpleGhostD τ ρ η γ m₀ m₁ zbar r)
          (simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r) ≤
      S * x * (1 - x) ^ 2 *
        (x * modelIncentive τ ρ η γ
          (Rtau τ ρ η γ zbar + eps) x y) := hspeed
    _ = deriv (fun u => min (p u).1 (p u).2) t := by
      rw [hderiv, planarVectorField_fst]
      ring

/-- Outside-window occupation estimate for the actual planar minimum path.
The speed lower bound is derived from the exact ODE and the compact
`d(r)`/`Delta_min(r)` constants. -/
theorem planarODEOn_outside_neighborhood_occupation_bound
    (S τ ρ η γ m₀ zbar m₁ eps r : ℝ)
    (p : ℝ → ℝ × ℝ) (a b : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 < eps) (hab : a ≤ b)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) p a b)
    (hbox : ∀ t ∈ Icc a b,
      (p t).1 ∈ Icc m₀ 1 ∧ (p t).2 ∈ Icc m₀ 1)
    (hpre : ∀ t ∈ Icc a b, min (p t).1 (p t).2 ≤ m₁)
    (hr : 0 < r)
    (hrle : r ≤ simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) :
    MeasureTheory.volume.real
      (planarOutsideNeighborhoodVisitSet p a b m₀ zbar r) ≤
      simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r := by
  let E := planarOutsideNeighborhoodVisitSet p a b m₀ zbar r
  let q := fun t => min (p t).1 (p t).2
  let d := simpleGhostD τ ρ η γ m₀ m₁ zbar r
  let dmin := simpleGhostDeltaMin τ ρ η γ m₀ m₁ zbar r
  let c := S * m₀ * (1 - m₁) ^ 2 * min d dmin
  have hm₀1 : m₀ ≤ 1 :=
    le_of_lt (lt_trans hghost.m₀_lt_zbar
      (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one))
  have hbox' : ∀ t ∈ Icc a b,
      p t ∈ Icc m₀ 1 ×ˢ Icc m₀ 1 := by
    intro t ht
    exact ⟨(hbox t ht).1, (hbox t ht).2⟩
  have hqac : AbsolutelyContinuousOnInterval q a b := by
    dsimp [q]
    exact planarODEOn_min_absolutelyContinuous
      S τ ρ η γ (Rtau τ ρ η γ zbar + eps) m₀ a b p
      hρ hη hghost.m₀_pos hm₀1 hab htraj hbox'
  have hqmono : MonotoneOn q (Icc a b) := by
    dsimp [q]
    exact planarODEOn_min_monotoneOn
      S τ ρ η γ m₀ zbar m₁ eps a b p hS hτ hτ1 hρ hρ1.le
      hη hη1 hγ hγ1 hghost heps.le htraj
      (by
        intro t ht
        exact ⟨(hbox t ht).1.1, (hbox t ht).1.2,
          (hbox t ht).2.1, (hbox t ht).2.2⟩)
  have hEmeas : MeasurableSet E :=
    planarOutsideNeighborhoodVisitSet_measurable
      S τ ρ η γ (Rtau τ ρ η γ zbar + eps) m₀ a b zbar r
      p hρ hη hghost.m₀_pos hab htraj
  have hEsub : E ⊆ Ioo a b := by
    intro t ht
    exact ht.1
  have hrad := simpleGhostPassageRadius_spec τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  have hrleft : r < zbar - m₀ := by
    have := hrad.2.2.1
    linarith
  have hrmax : r ≤ Real.log (1 / m₀) / 2 := le_trans hrle hrad.2.2.2
  have hdpos := simpleGhostD_pos τ ρ η γ m₀ m₁ zbar r
    hρ hη hγ hghost hr hrleft
  have hdminpos := simpleGhostDeltaMin_pos τ ρ η γ m₀ m₁ zbar r
    hτ hτ1 hρ (by linarith [hρ1]) hη hη1 hγ hγ1 hghost hr hrmax
  have hc : 0 < c := by
    dsimp [c, d, dmin]
    have h1m : 0 < 1 - m₁ := by linarith [hghost.m₁_lt_one]
    exact mul_pos (mul_pos (mul_pos hS hghost.m₀_pos)
      (sq_pos_of_pos h1m)) (lt_min hdpos hdminpos)
  have hspeed : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ E → c ≤ deriv q t := by
    filter_upwards [] with t
    intro htE
    have htIoo : t ∈ Ioo a b := htE.1
    have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self htIoo
    have hclamp : max a (min b t) = t := by
      rw [min_eq_right htIoo.2.le, max_eq_right htIoo.1.le]
    let x := min (p t).1 (p t).2
    let y := max (p t).1 (p t).2
    let state := planarClampedSortedState p a b t
    have hstate : state = (x, y) := by
      simp [state, planarClampedSortedState, hclamp, x, y]
    have hx : m₀ ≤ x := by
      dsimp [x]
      exact le_min (hbox t htIcc).1.1 (hbox t htIcc).2.1
    have hy : y ≤ 1 := by
      dsimp [y]
      exact max_le (hbox t htIcc).1.2 (hbox t htIcc).2.2
    have hxy : x ≤ y := by
      dsimp [x, y]
      exact min_le_max
    have hminUpper : x ≤ m₁ := by
      dsimp [x]
      exact hpre t htIcc
    have hxpos : 0 < x := lt_of_lt_of_le hghost.m₀_pos hx
    have hcompact :
        state ∈ simpleGhostCompactStateSet m₀ m₁ := by
      rw [hstate]
      constructor
      · exact ⟨⟨hx, hminUpper⟩, ⟨le_trans hx hxy, hy⟩⟩
      · exact hxy
    have hcompactPair : (x, y) ∈ simpleGhostCompactStateSet m₀ m₁ := by
      simpa [hstate] using hcompact
    have hsAsym := simpleGhostPairAsymmetry_eq_log_ratio
      m₀ m₁ (x, y) hghost.m₀_pos hcompactPair
    have hnotBoth :
        ¬ (simpleGhostPairDiagonal (x, y) ∈ Icc (zbar - r) (zbar + r) ∧
          simpleGhostPairAsymmetry m₀ (x, y) ∈ Icc 0 r) := by
      intro hb
      rw [← hstate] at hb
      apply htE.2
      change ((t ∈ Ioo a b ∧
        (fun u => simpleGhostPairDiagonal
          (planarClampedSortedState p a b u)) t ∈
            Icc (zbar - r) (zbar + r)) ∧
        (fun u => simpleGhostPairAsymmetry m₀
          (planarClampedSortedState p a b u)) t ∈ Icc 0 r)
      exact ⟨⟨htIoo, hb.1⟩, hb.2⟩
    let z := Real.sqrt (x * y)
    let s := Real.log (y / x) / 2
    have hz : z = Real.sqrt (x * y) := rfl
    have hs : s = Real.log (y / x) / 2 := rfl
    have hout : r ≤ |z - zbar| ∨ r ≤ s := by
      by_cases hZmem : z ∈ Icc (zbar - r) (zbar + r)
      · right
        have hAsymNot :
            ¬ simpleGhostPairAsymmetry m₀ (x, y) ∈ Icc 0 r := by
          intro hAsymMem
          apply hnotBoth
          exact ⟨by simpa [simpleGhostPairDiagonal, hz] using hZmem,
            hAsymMem⟩
        have hAsymNonneg :
            0 ≤ simpleGhostPairAsymmetry m₀ (x, y) := by
          rw [hsAsym]
          have hratio : 1 ≤ y / x := (one_le_div hxpos).2 hxy
          exact div_nonneg (Real.log_nonneg hratio) (by norm_num)
        have hAsymLarge :
            r ≤ simpleGhostPairAsymmetry m₀ (x, y) := by
          by_contra hnotle
          exact hAsymNot
            ⟨hAsymNonneg, le_of_lt (lt_of_not_ge hnotle)⟩
        rw [hsAsym, ← hs] at hAsymLarge
        exact hAsymLarge
      · left
        have hZlarge : r ≤ |z - zbar| := by
          by_contra hnotle
          have hsmall : |z - zbar| < r := lt_of_not_ge hnotle
          apply hZmem
          rcases abs_lt.mp hsmall with ⟨hlo, hhi⟩
          constructor <;> linarith
        exact hZlarge
    have hspeedPoint :=
      planarODEOn_min_deriv_ge_outside_speed
        S τ ρ η γ m₀ zbar m₁ eps r p a b t x y z s
        hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost hS heps.le
        htraj htIcc rfl rfl hx hminUpper hxy hy
        hz hs hout hr hrleft hrmax
    simpa [c, d, dmin, q, x] using hspeedPoint
  have hbound := measurable_occupation_time_le_of_uniform_speed
    q a b m₀ m₁ c E hab hc hqac hqmono hEmeas hEsub
    (by
      dsimp [q]
      exact le_min (hbox a ⟨le_rfl, hab⟩).1.1
        (hbox a ⟨le_rfl, hab⟩).2.1)
    (by
      dsimp [q]
      exact hpre b ⟨hab, le_rfl⟩)
    hspeed
  rw [simpleGhostK0_eq_K0Outside]
  simpa [simpleGhostK0, K0Outside, outsideSpeed, c, d, dmin] using hbound

/-- Conditional finite-interval passage bound obtained by partitioning all
interior times into the manuscript's inside and outside neighbourhood sets.
The actual trajectory existence and invariant-box hypotheses remain explicit. -/
theorem planarODEOn_finite_passage_time_bound
    (S τ ρ η γ m₀ zbar m₁ eps r : ℝ)
    (p : ℝ → ℝ × ℝ) (a b : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 < eps) (hab : a ≤ b)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) p a b)
    (hbox : ∀ t ∈ Icc a b,
      (p t).1 ∈ Icc m₀ 1 ∧ (p t).2 ∈ Icc m₀ 1)
    (hterminal : min (p b).1 (p b).2 = m₁)
    (hr : 0 < r)
    (hrle : r ≤ simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) :
    b - a ≤ simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r +
      Real.pi /
        (S * diagonalAminus ρ γ zbar r *
          Real.sqrt (RtauBminus τ ρ η γ zbar r * eps)) := by
  have hrad := simpleGhostPassageRadius_spec τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  have hmono : MonotoneOn (fun t => min (p t).1 (p t).2) (Icc a b) :=
    planarODEOn_min_monotoneOn
      S τ ρ η γ m₀ zbar m₁ eps a b p hS hτ hτ1 hρ hρ1.le
      hη hη1 hγ hγ1 hghost heps.le htraj
      (by
        intro t ht
        exact ⟨(hbox t ht).1.1, (hbox t ht).1.2,
          (hbox t ht).2.1, (hbox t ht).2.2⟩)
  have hpre : ∀ t ∈ Icc a b, min (p t).1 (p t).2 ≤ m₁ := by
    intro t ht
    have htb : b ∈ Icc a b := ⟨hab, le_rfl⟩
    calc
      min (p t).1 (p t).2 ≤ min (p b).1 (p b).2 :=
        hmono ht htb ht.2
      _ = m₁ := hterminal
  have hinside := planarODEOn_inside_neighborhood_occupation_bound
    S τ ρ η γ m₀ zbar m₁ eps r p a b hτ hτ1 hρ hρ1 hη hη1
    hγ hγ1 hghost hS heps hab htraj hbox hpre hr
    (le_trans hrle hrad.2.1)
  have houtside := planarODEOn_outside_neighborhood_occupation_bound
    S τ ρ η γ m₀ zbar m₁ eps r p a b hτ hτ1 hρ hρ1 hη hη1
    hγ hγ1 hghost hS heps hab htraj hbox hpre hr hrle
  have hcover :
      Ioo a b ⊆
        planarInsideNeighborhoodVisitSet p a b m₀ zbar r ∪
          planarOutsideNeighborhoodVisitSet p a b m₀ zbar r := by
    intro t ht
    by_cases hin :
        t ∈ planarInsideNeighborhoodVisitSet p a b m₀ zbar r
    · exact Or.inl hin
    · right
      change t ∈ Ioo a b ∧
        t ∉ planarInsideNeighborhoodVisitSet p a b m₀ zbar r
      exact ⟨ht, hin⟩
  have hunion_subset :
      planarInsideNeighborhoodVisitSet p a b m₀ zbar r ∪
        planarOutsideNeighborhoodVisitSet p a b m₀ zbar r ⊆ Icc a b := by
    intro t ht
    have htIoo : t ∈ Ioo a b := by
      rcases ht with hin | hout
      · change (t ∈ Ioo a b ∧ _) ∧ _ at hin
        exact hin.1.1
      · exact hout.1
    exact Ioo_subset_Icc_self htIoo
  have hunion_finite :
      MeasureTheory.volume
        (planarInsideNeighborhoodVisitSet p a b m₀ zbar r ∪
          planarOutsideNeighborhoodVisitSet p a b m₀ zbar r) < ⊤ :=
    MeasureTheory.measure_lt_top_of_subset hunion_subset
      (measure_Icc_lt_top (μ := MeasureTheory.volume)).ne
  calc
    b - a = MeasureTheory.volume.real (Ioo a b) := by
      simp [MeasureTheory.Measure.real, Real.volume_Ioo,
        sub_nonneg.mpr hab]
    _ ≤ MeasureTheory.volume.real
        (planarInsideNeighborhoodVisitSet p a b m₀ zbar r ∪
          planarOutsideNeighborhoodVisitSet p a b m₀ zbar r) :=
      MeasureTheory.measureReal_mono hcover hunion_finite.ne
    _ ≤ MeasureTheory.volume.real
          (planarInsideNeighborhoodVisitSet p a b m₀ zbar r) +
        MeasureTheory.volume.real
          (planarOutsideNeighborhoodVisitSet p a b m₀ zbar r) :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ Real.pi /
          (S * diagonalAminus ρ γ zbar r *
            Real.sqrt (RtauBminus τ ρ η γ zbar r * eps)) +
        simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r :=
      add_le_add hinside houtside
    _ = _ := by ring

/-- Non-circular pre-hitting estimate on an arbitrary finite interval.
Unlike `planarODEOn_finite_passage_time_bound`, this theorem assumes the
pre-hitting inequality directly and does not require a terminal equality. -/
theorem planarODEOn_pre_hitting_time_bound
    (S τ ρ η γ m₀ zbar m₁ eps r : ℝ)
    (p : ℝ → ℝ × ℝ) (a b : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 < eps) (hab : a ≤ b)
    (htraj : SatisfiesPlanarODEOn S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) p a b)
    (hbox : ∀ t ∈ Icc a b,
      (p t).1 ∈ Icc m₀ 1 ∧ (p t).2 ∈ Icc m₀ 1)
    (hpre : ∀ t ∈ Icc a b, min (p t).1 (p t).2 ≤ m₁)
    (hr : 0 < r)
    (hrle : r ≤ simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) :
    b - a ≤ simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r +
      Real.pi /
        (S * diagonalAminus ρ γ zbar r *
          Real.sqrt (RtauBminus τ ρ η γ zbar r * eps)) := by
  have hrad := simpleGhostPassageRadius_spec τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  have hinside := planarODEOn_inside_neighborhood_occupation_bound
    S τ ρ η γ m₀ zbar m₁ eps r p a b hτ hτ1 hρ hρ1 hη hη1
    hγ hγ1 hghost hS heps hab htraj hbox hpre hr
    (le_trans hrle hrad.2.1)
  have houtside := planarODEOn_outside_neighborhood_occupation_bound
    S τ ρ η γ m₀ zbar m₁ eps r p a b hτ hτ1 hρ hρ1 hη hη1
    hγ hγ1 hghost hS heps hab htraj hbox hpre hr hrle
  have hcover :
      Ioo a b ⊆
        planarInsideNeighborhoodVisitSet p a b m₀ zbar r ∪
          planarOutsideNeighborhoodVisitSet p a b m₀ zbar r := by
    intro t ht
    by_cases hin :
        t ∈ planarInsideNeighborhoodVisitSet p a b m₀ zbar r
    · exact Or.inl hin
    · right
      change t ∈ Ioo a b ∧
        t ∉ planarInsideNeighborhoodVisitSet p a b m₀ zbar r
      exact ⟨ht, hin⟩
  have hunion_subset :
      planarInsideNeighborhoodVisitSet p a b m₀ zbar r ∪
        planarOutsideNeighborhoodVisitSet p a b m₀ zbar r ⊆ Icc a b := by
    intro t ht
    have htIoo : t ∈ Ioo a b := by
      rcases ht with hin | hout
      · change (t ∈ Ioo a b ∧ _) ∧ _ at hin
        exact hin.1.1
      · exact hout.1
    exact Ioo_subset_Icc_self htIoo
  have hunion_finite :
      MeasureTheory.volume
        (planarInsideNeighborhoodVisitSet p a b m₀ zbar r ∪
          planarOutsideNeighborhoodVisitSet p a b m₀ zbar r) < ⊤ :=
    MeasureTheory.measure_lt_top_of_subset hunion_subset
      (measure_Icc_lt_top (μ := MeasureTheory.volume)).ne
  calc
    b - a = MeasureTheory.volume.real (Ioo a b) := by
      simp [MeasureTheory.Measure.real, Real.volume_Ioo,
        sub_nonneg.mpr hab]
    _ ≤ MeasureTheory.volume.real
        (planarInsideNeighborhoodVisitSet p a b m₀ zbar r ∪
          planarOutsideNeighborhoodVisitSet p a b m₀ zbar r) :=
      MeasureTheory.measureReal_mono hcover hunion_finite.ne
    _ ≤ MeasureTheory.volume.real
          (planarInsideNeighborhoodVisitSet p a b m₀ zbar r) +
        MeasureTheory.volume.real
          (planarOutsideNeighborhoodVisitSet p a b m₀ zbar r) :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ Real.pi /
          (S * diagonalAminus ρ γ zbar r *
            Real.sqrt (RtauBminus τ ρ η γ zbar r * eps)) +
        simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r :=
      add_le_add hinside houtside
    _ = _ := by ring

#print axioms planarODEOn_inside_neighborhood_occupation_bound
#print axioms planarODEOn_outside_neighborhood_occupation_bound
#print axioms planarODEOn_finite_passage_time_bound
#print axioms planarODEOn_pre_hitting_time_bound

/-- The probability coordinates associated with the manuscript's logit
coordinates. -/
noncomputable def logitProbabilities (θ : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sigmoid θ.1, Real.sigmoid θ.2)

noncomputable def logOdds (x : ℝ) : ℝ :=
  Real.log (x / (1 - x))

noncomputable def probabilityLogit (p : ℝ × ℝ) : ℝ × ℝ :=
  (logOdds p.1, logOdds p.2)

theorem sigmoid_logOdds {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Real.sigmoid (logOdds x) = x := by
  have hden : 0 < 1 - x := sub_pos.mpr hx1
  have hratio : 0 < x / (1 - x) := div_pos hx hden
  rw [logOdds, Real.sigmoid_def, Real.exp_neg, Real.exp_log hratio]
  field_simp
  ring

theorem logitProbabilities_probabilityLogit
    (p : ℝ × ℝ) (hp : p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1) :
    logitProbabilities (probabilityLogit p) = p := by
  change (Real.sigmoid (logOdds p.1), Real.sigmoid (logOdds p.2)) = p
  exact Prod.ext (sigmoid_logOdds hp.1.1 hp.1.2)
    (sigmoid_logOdds hp.2.1 hp.2.2)

theorem logOdds_hasDerivAt {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt logOdds (1 / (x * (1 - x))) x := by
  have hden : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx1)
  have hratio : 0 < x / (1 - x) := div_pos hx (sub_pos.mpr hx1)
  have hquot : HasDerivAt (fun y : ℝ => y / (1 - y))
      (((1 - x) + x) / (1 - x) ^ 2) x := by
    convert (hasDerivAt_id x).div
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) hden using 1
    · funext y
      rfl
    · simp
  have hlog := (Real.hasDerivAt_log hratio.ne').comp x hquot
  convert hlog using 1
  · rfl
  · field_simp
    ring

/-- The exact logit-coordinate vector field from (2.4). -/
noncomputable def logitVectorField
    (S τ ρ η γ C : ℝ) (θ : ℝ × ℝ) : ℝ × ℝ :=
  let x := (logitProbabilities θ).1
  let y := (logitProbabilities θ).2
  (S * x * (1 - x) * modelIncentive τ ρ η γ C x y,
    S * y * (1 - y) * modelIncentive τ ρ η γ C y x)

theorem logitProbabilities_mem_openSquare (θ : ℝ × ℝ) :
    (logitProbabilities θ).1 ∈ Ioo 0 1 ∧
      (logitProbabilities θ).2 ∈ Ioo 0 1 := by
  simp [logitProbabilities, Real.sigmoid_pos, Real.sigmoid_lt_one]

/-- Smoothness of the incentive on the open probability square. -/
theorem modelIncentive_pair_contDiffAt
    (τ ρ η γ C : ℝ) (p : ℝ × ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hx : 0 < p.1) (hx1 : p.1 < 1)
    (hy : 0 < p.2) (hy1 : p.2 < 1) :
    ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => modelIncentive τ ρ η γ C q.1 q.2) p := by
  have hq1 := Q1_pos ρ η p.1 p.2 hρ hη hx hx1 hy hy1
  have hq2 := Q2_pos ρ η p.1 p.2 hρ hη hx hx1 hy hy1
  have hq3 := Q3_pos ρ η p.1 p.2 hρ hx hx1 hy hy1
  have hxy : 0 < p.1 * p.2 := mul_pos hx hy
  have hQ1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Q1 ρ η q.1 q.2) p := by
    unfold Q1
    fun_prop
  have hQ2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Q2 ρ η q.1 q.2) p := by
    unfold Q2
    fun_prop
  have hQ3 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Q3 ρ η q.1 q.2) p := by
    unfold Q3
    fun_prop
  have hpow1 : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => Real.rpow (Q1 ρ η q.1 q.2) (γ - 1)) p := by
    have hpow : ContDiffAt ℝ 1
        (fun t : ℝ => t ^ (γ - 1)) (Q1 ρ η p.1 p.2) :=
      Real.contDiffAt_rpow_const_of_ne (x := Q1 ρ η p.1 p.2)
        (p := γ - 1) (n := 1) hq1.ne'
    convert hpow.comp p hQ1 using 1 <;> rfl
  have hpow2 : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => Real.rpow (Q2 ρ η q.1 q.2) (γ - 1)) p := by
    have hpow : ContDiffAt ℝ 1
        (fun t : ℝ => t ^ (γ - 1)) (Q2 ρ η p.1 p.2) :=
      Real.contDiffAt_rpow_const_of_ne (x := Q2 ρ η p.1 p.2)
        (p := γ - 1) (n := 1) hq2.ne'
    convert hpow.comp p hQ2 using 1 <;> rfl
  have hpow3 : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => Real.rpow (Q3 ρ η q.1 q.2) (γ - 1)) p := by
    have hpow : ContDiffAt ℝ 1
        (fun t : ℝ => t ^ (γ - 1)) (Q3 ρ η p.1 p.2) :=
      Real.contDiffAt_rpow_const_of_ne (x := Q3 ρ η p.1 p.2)
        (p := γ - 1) (n := 1) hq3.ne'
    convert hpow.comp p hQ3 using 1 <;> rfl
  have hxyfun : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => q.1 * q.2) p := by
    fun_prop
  have hpowxy : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => Real.rpow (q.1 * q.2) (γ - 1)) p := by
    have hpow : ContDiffAt ℝ 1
        (fun t : ℝ => t ^ (γ - 1)) (p.1 * p.2) :=
      Real.contDiffAt_rpow_const_of_ne (x := p.1 * p.2)
        (p := γ - 1) (n := 1) hxy.ne'
    convert hpow.comp p hxyfun using 1 <;> rfl
  have hd1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => dQ1Own ρ η q.2) p := by
    unfold dQ1Own
    fun_prop
  have hd2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => dQ2Own ρ η q.2) p := by
    unfold dQ2Own
    fun_prop
  have hd3 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => dQ3Own ρ q.2) p := by
    unfold dQ3Own
    fun_prop
  have hterm1 : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ =>
        τ * Real.rpow (Q1 ρ η q.1 q.2) (γ - 1) * dQ1Own ρ η q.2) p := by
    exact (contDiffAt_const.mul hpow1).mul hd1
  have hterm2 : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ =>
        (1 - 2 * τ) * Real.rpow (Q2 ρ η q.1 q.2) (γ - 1) *
          dQ2Own ρ η q.2) p := by
    exact (contDiffAt_const.mul hpow2).mul hd2
  have hterm3 : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ =>
        τ * Real.rpow (Q3 ρ η q.1 q.2) (γ - 1) * dQ3Own ρ q.2) p := by
    exact (contDiffAt_const.mul hpow3).mul hd3
  have hrisk : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ =>
        C * γ * Real.rpow ρ γ * Real.rpow (q.1 * q.2) (γ - 1) * q.2) p := by
    have hconst : ContDiffAt ℝ 1
        (fun _ : ℝ × ℝ => C * γ * Real.rpow ρ γ) p := contDiffAt_const
    have hcoord : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => q.2) p := by
      fun_prop
    exact (hconst.mul hpowxy).mul hcoord
  have hγconst : ContDiffAt ℝ 1 (fun _ : ℝ × ℝ => γ) p :=
    contDiffAt_const
  have hweighted := hγconst.mul ((hterm1.add hterm2).add hterm3)
  unfold modelIncentive modelPayoffSlope
  exact hweighted.add hrisk

/-- The actual logit field is C¹ at every finite logit state. The payoff
arguments remain strictly between zero and one there, so real powers are
smooth even when their exponent is below one. -/
theorem logitVectorField_contDiffAt
    (S τ ρ η γ C : ℝ) (θ : ℝ × ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) :
    ContDiffAt ℝ 1 (logitVectorField S τ ρ η γ C) θ := by
  have hxy := logitProbabilities_mem_openSquare θ
  have hx := hxy.1.1
  have hx1 := hxy.1.2
  have hy := hxy.2.1
  have hy1 := hxy.2.2
  have hsigmoid : ContDiffAt ℝ 1 Real.sigmoid θ.1 := by
    have hsig : ContDiffAt ℝ ⊤ Real.sigmoid θ.1 :=
      contDiff_sigmoid.contDiffAt
    exact hsig.of_le (by norm_num)
  have hxmap : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => Real.sigmoid q.1) θ := by
    exact hsigmoid.comp θ contDiffAt_fst
  have hymap : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => Real.sigmoid q.2) θ := by
    have hs : ContDiffAt ℝ 1 Real.sigmoid θ.2 := by
      have hsig : ContDiffAt ℝ ⊤ Real.sigmoid θ.2 :=
        contDiff_sigmoid.contDiffAt
      exact hsig.of_le (by norm_num)
    exact hs.comp θ contDiffAt_snd
  have hprob : ContDiffAt ℝ 1 logitProbabilities θ := by
    unfold logitProbabilities
    exact hxmap.prodMk hymap
  have hmodel :
      ContDiffAt ℝ 1
        (fun p : ℝ × ℝ => modelIncentive τ ρ η γ C p.1 p.2)
        (logitProbabilities θ) :=
    modelIncentive_pair_contDiffAt τ ρ η γ C (logitProbabilities θ)
      hρ hη hx hx1 hy hy1
  have hmodelComp := hmodel.comp θ hprob
  have hfst : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ =>
        S * Real.sigmoid q.1 * (1 - Real.sigmoid q.1) *
          modelIncentive τ ρ η γ C (Real.sigmoid q.1) (Real.sigmoid q.2)) θ := by
    have hfactor : ContDiffAt ℝ 1
        (fun q : ℝ × ℝ =>
          S * Real.sigmoid q.1 * (1 - Real.sigmoid q.1)) θ := by
      exact (contDiffAt_const.mul hxmap).mul
        (contDiffAt_const.sub hxmap)
    have hmodel' :
        ContDiffAt ℝ 1
          (fun q : ℝ × ℝ =>
            modelIncentive τ ρ η γ C (Real.sigmoid q.1) (Real.sigmoid q.2)) θ := by
      convert hmodelComp using 1 <;> rfl
    exact hfactor.mul hmodel'
  have hsnd : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ =>
        S * Real.sigmoid q.2 * (1 - Real.sigmoid q.2) *
          modelIncentive τ ρ η γ C (Real.sigmoid q.2) (Real.sigmoid q.1)) θ := by
    have hfactor : ContDiffAt ℝ 1
        (fun q : ℝ × ℝ =>
          S * Real.sigmoid q.2 * (1 - Real.sigmoid q.2)) θ := by
      exact (contDiffAt_const.mul hymap).mul
        (contDiffAt_const.sub hymap)
    have hmodel' :
        ContDiffAt ℝ 1
          (fun q : ℝ × ℝ =>
            modelIncentive τ ρ η γ C (Real.sigmoid q.2) (Real.sigmoid q.1)) θ := by
      have hmodelSwap :
          ContDiffAt ℝ 1
            (fun p : ℝ × ℝ => modelIncentive τ ρ η γ C p.1 p.2)
            ((logitProbabilities θ).2, (logitProbabilities θ).1) :=
        modelIncentive_pair_contDiffAt τ ρ η γ C
          ((logitProbabilities θ).2, (logitProbabilities θ).1)
          hρ hη hy hy1 hx hx1
      have hprobSwap : ContDiffAt ℝ 1
          (fun q : ℝ × ℝ => (Real.sigmoid q.2, Real.sigmoid q.1)) θ := by
        exact hymap.prodMk hxmap
      have hmodelSwapComp := hmodelSwap.comp θ hprobSwap
      convert hmodelSwapComp using 1 <;> rfl
    exact hfactor.mul hmodel'
  change ContDiffAt ℝ 1
    (fun q : ℝ × ℝ =>
      (S * Real.sigmoid q.1 * (1 - Real.sigmoid q.1) *
          modelIncentive τ ρ η γ C (Real.sigmoid q.1) (Real.sigmoid q.2),
        S * Real.sigmoid q.2 * (1 - Real.sigmoid q.2) *
          modelIncentive τ ρ η γ C (Real.sigmoid q.2) (Real.sigmoid q.1))) θ
  exact hfst.prodMk hsnd

/-- The logit vector field is locally Lipschitz, as required by the
Picard--Lindelöf theorem. -/
theorem logitVectorField_locally_lipschitz
    (S τ ρ η γ C : ℝ) (θ : ℝ × ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) :
    ∃ K : NNReal, ∃ U ∈ 𝓝 θ,
      LipschitzOnWith K (logitVectorField S τ ρ η γ C) U :=
  (logitVectorField_contDiffAt S τ ρ η γ C θ hρ hη).exists_lipschitzOnWith

/-- A logit trajectory solves the manuscript's autonomous equation on an open
time interval. -/
def logitODEOn
    (S τ ρ η γ C : ℝ) (θ : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Ioo a b,
    HasDerivAt θ (logitVectorField S τ ρ η γ C (θ t)) t

/-- Every finite logit state has a local solution of the exact logit ODE.
This is the local Picard--Lindelöf conclusion; it does not assert global
existence. -/
theorem exists_logitODEOn_near
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) :
    ∃ ε > 0, ∃ θ : ℝ → ℝ × ℝ,
      θ 0 = θ₀ ∧ logitODEOn S τ ρ η γ C θ (-ε) ε := by
  obtain ⟨θ, hθ₀, ε, hε, hθ⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (logitVectorField_contDiffAt S τ ρ η γ C θ₀ hρ hη) 0
  refine ⟨ε, hε, θ, hθ₀, ?_⟩
  simpa [logitODEOn] using hθ

/-- The sigmoid image of any logit solution solves the probability-coordinate
ODE, with exactly the manuscript's vector field. -/
theorem logitODEOn_to_planarVectorField
    (S τ ρ η γ C : ℝ) (θ : ℝ → ℝ × ℝ) (a b t : ℝ)
    (ht : t ∈ Ioo a b) (hθ : logitODEOn S τ ρ η γ C θ a b) :
    HasDerivAt (fun s => logitProbabilities (θ s))
      (planarVectorField S τ ρ η γ C
        (logitProbabilities (θ t)).1 (logitProbabilities (θ t)).2) t := by
  have hθt := hθ t ht
  have hfst := (Real.hasDerivAt_sigmoid (θ t).1).comp t hθt.fst
  have hsnd := (Real.hasDerivAt_sigmoid (θ t).2).comp t hθt.snd
  have hfstRaw : HasDerivAt
      (Real.sigmoid ∘ fun s => (θ s).1)
      (Real.sigmoid (θ t).1 * (1 - Real.sigmoid (θ t).1) *
        (logitVectorField S τ ρ η γ C (θ t)).1) t := by
    exact hfst
  have hfst' : HasDerivAt
      (Real.sigmoid ∘ fun s => (θ s).1)
      (S * (Real.sigmoid (θ t).1) ^ 2 *
        (1 - Real.sigmoid (θ t).1) ^ 2 *
        modelIncentive τ ρ η γ C (Real.sigmoid (θ t).1)
          (Real.sigmoid (θ t).2)) t := by
    apply hfstRaw.congr_deriv
    simp [logitVectorField, logitProbabilities]
    ring
  have hsndRaw : HasDerivAt
      (Real.sigmoid ∘ fun s => (θ s).2)
      (Real.sigmoid (θ t).2 * (1 - Real.sigmoid (θ t).2) *
        (logitVectorField S τ ρ η γ C (θ t)).2) t := by
    exact hsnd
  have hsnd' : HasDerivAt
      (Real.sigmoid ∘ fun s => (θ s).2)
      (S * (Real.sigmoid (θ t).2) ^ 2 *
        (1 - Real.sigmoid (θ t).2) ^ 2 *
        modelIncentive τ ρ η γ C (Real.sigmoid (θ t).2)
          (Real.sigmoid (θ t).1)) t := by
    apply hsndRaw.congr_deriv
    simp [logitVectorField, logitProbabilities]
    ring
  change HasDerivAt
    (fun s => (Real.sigmoid (θ s).1, Real.sigmoid (θ s).2))
    (planarVectorField S τ ρ η γ C
      (Real.sigmoid (θ t).1) (Real.sigmoid (θ t).2)) t
  exact hfst'.prodMk hsnd'

/-- A local solution of the logit system gives a local solution of the
manuscript's probability system, and its probabilities stay in the open
square throughout that interval. -/
theorem exists_planarVectorField_solution_near
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) :
    ∃ ε > 0, ∃ p : ℝ → ℝ × ℝ,
      p 0 = logitProbabilities θ₀ ∧
      ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt p
          (planarVectorField S τ ρ η γ C (p t).1 (p t).2) t ∧
        (p t).1 ∈ Ioo 0 1 ∧ (p t).2 ∈ Ioo 0 1 := by
  obtain ⟨ε, hε, θ, hθ₀, hθ⟩ :=
    exists_logitODEOn_near S τ ρ η γ C θ₀ hρ hη
  refine ⟨ε, hε, fun t => logitProbabilities (θ t), ?_, ?_⟩
  · simp [hθ₀]
  · intro t ht
    refine ⟨?_, ?_⟩
    · simpa using
        (logitODEOn_to_planarVectorField S τ ρ η γ C θ (-ε) ε t ht hθ)
    · exact logitProbabilities_mem_openSquare (θ t)

private theorem affine_logit_weighted_derivative_bound
    (x q q₀ q₁ d : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hq₀ : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1)
    (hq₁ : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hleft : q = q₀ + x * d)
    (hright : q = q₁ - (1 - x) * d) :
    x * (1 - x) * |d| ≤ q ∧ x * (1 - x) * |d| ≤ 1 - q := by
  by_cases hd : 0 ≤ d
  · rw [abs_of_nonneg hd]
    constructor
    · nlinarith [mul_nonneg (sq_nonneg x) hd]
    · nlinarith [mul_nonneg (sq_nonneg (1 - x)) hd]
  · have hd' : d ≤ 0 := le_of_not_ge hd
    rw [abs_of_nonpos hd']
    constructor
    · nlinarith [mul_nonneg (sq_nonneg (1 - x)) (neg_nonneg.mpr hd')]
    · nlinarith [mul_nonneg (sq_nonneg x) (neg_nonneg.mpr hd')]

private theorem affine_logit_power_derivative_abs_le_one
    (x q d γ : ℝ)
    (hx : 0 < x) (hx1 : x < 1)
    (hq : 0 < q) (hq1 : q ≤ 1)
    (hγ : 0 < γ)
    (hweight : x * (1 - x) * |d| ≤ q) :
    |x * (1 - x) * Real.rpow q (γ - 1) * d| ≤ 1 := by
  have hp : 0 < Real.rpow q (γ - 1) := Real.rpow_pos_of_pos hq _
  have hnonneg : 0 ≤ x * (1 - x) :=
    mul_nonneg (le_of_lt hx) (by linarith)
  have habs :
      |x * (1 - x) * Real.rpow q (γ - 1) * d| =
        x * (1 - x) * |d| * Real.rpow q (γ - 1) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hx.le,
      abs_of_nonneg (sub_nonneg.mpr hx1.le), abs_of_pos hp]
    ring
  rw [habs]
  calc
    x * (1 - x) * |d| * Real.rpow q (γ - 1) =
        (x * (1 - x) * |d|) * Real.rpow q (γ - 1) := by ring
    _ ≤ q * Real.rpow q (γ - 1) :=
      mul_le_mul_of_nonneg_right hweight hp.le
    _ = Real.rpow q γ := rpow_mul_sub_one q γ hq
    _ ≤ 1 := Real.rpow_le_one hq.le hq1 hγ.le

private theorem Q1_logit_power_derivative_abs_le_one
    (ρ η γ x y : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    |x * (1 - x) * Real.rpow (Q1 ρ η x y) (γ - 1) *
      dQ1Own ρ η y| ≤ 1 := by
  have hq := Q1_pos ρ η x y hρ hη hx hx1 hy hy1
  have hqBounds := Q1_unit_interval ρ η x y hρ.le hρ1.le hη hη1
    hx.le hx1.le hy.le hy1.le
  have hq0 := Q1_unit_interval ρ η 0 y hρ.le hρ1.le hη hη1
    (by norm_num) (by norm_num) hy.le hy1.le
  have hq1 := Q1_unit_interval ρ η 1 y hρ.le hρ1.le hη hη1
    (by norm_num) (by norm_num) hy.le hy1.le
  have hleft : Q1 ρ η x y = Q1 ρ η 0 y + x * dQ1Own ρ η y := by
    simpa [mul_comm] using Q1_affine_first ρ η 0 y x
  have hrightAux : Q1 ρ η 1 y = Q1 ρ η x y +
      (1 - x) * dQ1Own ρ η y := by
    have h := Q1_affine_first ρ η x y (1 - x)
    simpa [add_sub_cancel, mul_comm] using h
  have hbounds := affine_logit_weighted_derivative_bound x
    (Q1 ρ η x y) (Q1 ρ η 0 y) (Q1 ρ η 1 y) (dQ1Own ρ η y)
    hx.le hx1.le hq0.1 hq0.2 hq1.1 hq1.2 hleft
    (by nlinarith [hrightAux])
  exact affine_logit_power_derivative_abs_le_one x (Q1 ρ η x y)
    (dQ1Own ρ η y) γ hx hx1 hq hqBounds.2 hγ hbounds.1

private theorem Q2_logit_power_derivative_abs_le_one
    (ρ η γ x y : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    |x * (1 - x) * Real.rpow (Q2 ρ η x y) (γ - 1) *
      dQ2Own ρ η y| ≤ 1 := by
  have hq := Q2_pos ρ η x y hρ hη hx hx1 hy hy1
  have hqBounds := Q2_unit_interval ρ η x y hρ.le hρ1.le hη hη1
    hx.le hx1.le hy.le hy1.le
  have hq0 := Q2_unit_interval ρ η 0 y hρ.le hρ1.le hη hη1
    (by norm_num) (by norm_num) hy.le hy1.le
  have hq1 := Q2_unit_interval ρ η 1 y hρ.le hρ1.le hη hη1
    (by norm_num) (by norm_num) hy.le hy1.le
  have hleft : Q2 ρ η x y = Q2 ρ η 0 y + x * dQ2Own ρ η y := by
    simpa [mul_comm] using Q2_affine_first ρ η 0 y x
  have hrightAux : Q2 ρ η 1 y = Q2 ρ η x y +
      (1 - x) * dQ2Own ρ η y := by
    have h := Q2_affine_first ρ η x y (1 - x)
    simpa [add_sub_cancel, mul_comm] using h
  have hbounds := affine_logit_weighted_derivative_bound x
    (Q2 ρ η x y) (Q2 ρ η 0 y) (Q2 ρ η 1 y) (dQ2Own ρ η y)
    hx.le hx1.le hq0.1 hq0.2 hq1.1 hq1.2 hleft
    (by nlinarith [hrightAux])
  exact affine_logit_power_derivative_abs_le_one x (Q2 ρ η x y)
    (dQ2Own ρ η y) γ hx hx1 hq hqBounds.2 hγ hbounds.1

private theorem Q3_logit_power_derivative_abs_le_one
    (ρ γ x y : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 < γ)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    |x * (1 - x) * Real.rpow (Q3 ρ 0 x y) (γ - 1) *
      dQ3Own ρ y| ≤ 1 := by
  have hq := Q3_pos ρ 0 x y hρ hx hx1 hy hy1
  have hqBounds := Q3_unit_interval ρ 0 x y hρ.le hρ1.le
    hx.le hx1.le hy.le hy1.le
  have hq0 := Q3_unit_interval ρ 0 0 y hρ.le hρ1.le
    (by norm_num) (by norm_num) hy.le hy1.le
  have hq1 := Q3_unit_interval ρ 0 1 y hρ.le hρ1.le
    (by norm_num) (by norm_num) hy.le hy1.le
  have hleft : Q3 ρ 0 x y = Q3 ρ 0 0 y + x * dQ3Own ρ y := by
    simpa [mul_comm] using Q3_affine_first ρ 0 0 y x
  have hrightAux : Q3 ρ 0 1 y = Q3 ρ 0 x y +
      (1 - x) * dQ3Own ρ y := by
    have h := Q3_affine_first ρ 0 x y (1 - x)
    simpa [add_sub_cancel, mul_comm] using h
  have hbounds := affine_logit_weighted_derivative_bound x
    (Q3 ρ 0 x y) (Q3 ρ 0 0 y) (Q3 ρ 0 1 y) (dQ3Own ρ y)
    hx.le hx1.le hq0.1 hq0.2 hq1.1 hq1.2 hleft
    (by nlinarith [hrightAux])
  exact affine_logit_power_derivative_abs_le_one x (Q3 ρ 0 x y)
    (dQ3Own ρ y) γ hx hx1 hq hqBounds.2 hγ hbounds.1

private theorem logit_weighted_payoff_slope_abs_le
    (τ ρ η γ x y : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    |x * (1 - x) * γ * modelPayoffSlope τ ρ η γ x y| ≤ γ := by
  have hq1 := Q1_logit_power_derivative_abs_le_one ρ η γ x y
    hρ hρ1 hη hη1 hγ hx hx1 hy hy1
  have hq2 := Q2_logit_power_derivative_abs_le_one ρ η γ x y
    hρ hρ1 hη hη1 hγ hx hx1 hy hy1
  have hq3 := Q3_logit_power_derivative_abs_le_one ρ γ x y
    hρ hρ1 hγ hx hx1 hy hy1
  have htau2 : 0 ≤ 1 - 2 * τ := by linarith
  have hterm1 :
      |x * (1 - x) * γ * τ *
        Real.rpow (Q1 ρ η x y) (γ - 1) * dQ1Own ρ η y| ≤ γ * τ := by
    have hrepr :
        x * (1 - x) * γ * τ *
            Real.rpow (Q1 ρ η x y) (γ - 1) * dQ1Own ρ η y =
          (γ * τ) *
            (x * (1 - x) * Real.rpow (Q1 ρ η x y) (γ - 1) *
              dQ1Own ρ η y) := by ring
    rw [hrepr, abs_mul, abs_of_nonneg (mul_nonneg hγ.le hτ)]
    simpa using mul_le_mul_of_nonneg_left hq1 (mul_nonneg hγ.le hτ)
  have hterm2 :
      |x * (1 - x) * γ * (1 - 2 * τ) *
        Real.rpow (Q2 ρ η x y) (γ - 1) * dQ2Own ρ η y| ≤
          γ * (1 - 2 * τ) := by
    have hrepr :
        x * (1 - x) * γ * (1 - 2 * τ) *
            Real.rpow (Q2 ρ η x y) (γ - 1) * dQ2Own ρ η y =
          (γ * (1 - 2 * τ)) *
            (x * (1 - x) * Real.rpow (Q2 ρ η x y) (γ - 1) *
              dQ2Own ρ η y) := by ring
    rw [hrepr, abs_mul, abs_of_nonneg (mul_nonneg hγ.le htau2)]
    simpa using mul_le_mul_of_nonneg_left hq2 (mul_nonneg hγ.le htau2)
  have hterm3 :
      |x * (1 - x) * γ * τ *
        Real.rpow (Q3 ρ η x y) (γ - 1) * dQ3Own ρ y| ≤ γ * τ := by
    have hrepr :
        x * (1 - x) * γ * τ *
            Real.rpow (Q3 ρ η x y) (γ - 1) * dQ3Own ρ y =
          (γ * τ) *
            (x * (1 - x) * Real.rpow (Q3 ρ η x y) (γ - 1) *
              dQ3Own ρ y) := by ring
    rw [hrepr, abs_mul, abs_of_nonneg (mul_nonneg hγ.le hτ)]
    simpa [Q3] using mul_le_mul_of_nonneg_left hq3 (mul_nonneg hγ.le hτ)
  have hsum :
      x * (1 - x) * γ * modelPayoffSlope τ ρ η γ x y =
        x * (1 - x) * γ * τ *
            Real.rpow (Q1 ρ η x y) (γ - 1) * dQ1Own ρ η y +
          x * (1 - x) * γ * (1 - 2 * τ) *
            Real.rpow (Q2 ρ η x y) (γ - 1) * dQ2Own ρ η y +
          x * (1 - x) * γ * τ *
            Real.rpow (Q3 ρ η x y) (γ - 1) * dQ3Own ρ y := by
    unfold modelPayoffSlope
    ring
  rw [hsum]
  calc
    |x * (1 - x) * γ * τ *
          Real.rpow (Q1 ρ η x y) (γ - 1) * dQ1Own ρ η y +
        x * (1 - x) * γ * (1 - 2 * τ) *
          Real.rpow (Q2 ρ η x y) (γ - 1) * dQ2Own ρ η y +
        x * (1 - x) * γ * τ *
          Real.rpow (Q3 ρ η x y) (γ - 1) * dQ3Own ρ y|
      ≤ |x * (1 - x) * γ * τ *
            Real.rpow (Q1 ρ η x y) (γ - 1) * dQ1Own ρ η y| +
        |x * (1 - x) * γ * (1 - 2 * τ) *
            Real.rpow (Q2 ρ η x y) (γ - 1) * dQ2Own ρ η y| +
        |x * (1 - x) * γ * τ *
            Real.rpow (Q3 ρ η x y) (γ - 1) * dQ3Own ρ y| := by
          exact (abs_add_le _ _).trans
            (add_le_add_left (abs_add_le _ _) _)
    _ ≤ γ * τ + γ * (1 - 2 * τ) + γ * τ :=
      add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = γ := by ring

private theorem logit_risk_term_abs_le
    (ρ C γ x y : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 < γ)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    |x * (1 - x) * C * γ * Real.rpow ρ γ *
      Real.rpow (x * y) (γ - 1) * y| ≤ |C| * γ := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hxy1 : x * y ≤ 1 := by
    calc
      x * y ≤ 1 * y := mul_le_mul_of_nonneg_right hx1.le hy.le
      _ = y := one_mul y
      _ ≤ 1 := hy1.le
  have hρpow := Real.rpow_pos_of_pos hρ γ
  have hρpow1 := Real.rpow_le_one hρ.le hρ1.le hγ.le
  have hxyPow := Real.rpow_pos_of_pos hxy γ
  have hxyPow1 := Real.rpow_le_one hxy.le hxy1 hγ.le
  have hcancel :
      Real.rpow (x * y) (γ - 1) * (x * (1 - x) * y) =
        Real.rpow (x * y) γ * (1 - x) := by
    calc
      Real.rpow (x * y) (γ - 1) * (x * (1 - x) * y) =
          (x * y) * Real.rpow (x * y) (γ - 1) * (1 - x) := by ring
      _ = Real.rpow (x * y) γ * (1 - x) := by
        rw [rpow_mul_sub_one (x * y) γ hxy]
  have hcore_nonneg :
      0 ≤ γ * (Real.rpow ρ γ *
        (Real.rpow (x * y) (γ - 1) * (x * (1 - x) * y))) := by
    rw [hcancel]
    exact mul_nonneg hγ.le
      (mul_nonneg hρpow.le (mul_nonneg hxyPow.le (by linarith)))
  have hcore_le :
      Real.rpow ρ γ *
        (Real.rpow (x * y) (γ - 1) * (x * (1 - x) * y)) ≤ 1 := by
    rw [hcancel]
    have h1x : 0 ≤ 1 - x := by linarith
    calc
      Real.rpow ρ γ * (Real.rpow (x * y) γ * (1 - x)) ≤
          Real.rpow ρ γ * (1 - x) := by
            apply mul_le_mul_of_nonneg_left _ hρpow.le
            simpa using mul_le_mul_of_nonneg_right hxyPow1 h1x
      _ ≤ 1 * (1 - x) :=
        mul_le_mul_of_nonneg_right hρpow1 h1x
      _ ≤ 1 := by nlinarith
  have hrepr :
      x * (1 - x) * C * γ * Real.rpow ρ γ *
        Real.rpow (x * y) (γ - 1) * y =
        C * (γ * (Real.rpow ρ γ *
          (Real.rpow (x * y) (γ - 1) * (x * (1 - x) * y)))) := by ring
  rw [hrepr, abs_mul, abs_of_nonneg hcore_nonneg]
  calc
    |C| * (γ * (Real.rpow ρ γ *
        (Real.rpow (x * y) (γ - 1) * (x * (1 - x) * y)))) ≤
      |C| * (γ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcore_le hγ.le) (abs_nonneg C)
    _ = |C| * γ := by ring

private theorem logit_weighted_incentive_abs_le
    (τ ρ η γ C x y : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    |x * (1 - x) * modelIncentive τ ρ η γ C x y| ≤
      γ * (1 + |C|) := by
  have hpay := logit_weighted_payoff_slope_abs_le τ ρ η γ x y
    hτ hτ1 hρ hρ1 hη hη1 hγ hx hx1 hy hy1
  have hrisk := logit_risk_term_abs_le ρ C γ x y
    hρ hρ1 hγ hx hx1 hy hy1
  have hsum :
      x * (1 - x) * modelIncentive τ ρ η γ C x y =
        x * (1 - x) * γ * modelPayoffSlope τ ρ η γ x y +
          x * (1 - x) * C * γ * Real.rpow ρ γ *
            Real.rpow (x * y) (γ - 1) * y := by
    unfold modelIncentive
    ring
  rw [hsum]
  calc
    |x * (1 - x) * γ * modelPayoffSlope τ ρ η γ x y +
        x * (1 - x) * C * γ * Real.rpow ρ γ *
          Real.rpow (x * y) (γ - 1) * y| ≤
      |x * (1 - x) * γ * modelPayoffSlope τ ρ η γ x y| +
        |x * (1 - x) * C * γ * Real.rpow ρ γ *
          Real.rpow (x * y) (γ - 1) * y| := abs_add_le _ _
    _ ≤ γ + |C| * γ := add_le_add hpay hrisk
    _ = γ * (1 + |C|) := by ring

theorem logitVectorField_fst_abs_le
    (S τ ρ η γ C : ℝ) (θ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ) :
    |(logitVectorField S τ ρ η γ C θ).1| ≤
      S * γ * (1 + |C|) := by
  let x := Real.sigmoid θ.1
  let y := Real.sigmoid θ.2
  have hx : 0 < x := by dsimp [x]; exact Real.sigmoid_pos _
  have hx1 : x < 1 := by dsimp [x]; exact Real.sigmoid_lt_one _
  have hy : 0 < y := by dsimp [y]; exact Real.sigmoid_pos _
  have hy1 : y < 1 := by dsimp [y]; exact Real.sigmoid_lt_one _
  have hinc := logit_weighted_incentive_abs_le τ ρ η γ C x y
    hτ hτ1 hρ hρ1 hη hη1 hγ hx hx1 hy hy1
  have hrepr :
      (logitVectorField S τ ρ η γ C θ).1 =
        S * (x * (1 - x) * modelIncentive τ ρ η γ C x y) := by
    simp [logitVectorField, logitProbabilities, x, y]
    ring
  rw [hrepr, abs_mul, abs_of_nonneg hS]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hinc hS

theorem logitVectorField_snd_abs_le
    (S τ ρ η γ C : ℝ) (θ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ) :
    |(logitVectorField S τ ρ η γ C θ).2| ≤
      S * γ * (1 + |C|) := by
  have hfst := logitVectorField_fst_abs_le S τ ρ η γ C (θ.2, θ.1)
    hS hτ hτ1 hρ hρ1 hη hη1 hγ
  have hswap :
      (logitVectorField S τ ρ η γ C θ).2 =
        (logitVectorField S τ ρ η γ C (θ.2, θ.1)).1 := by
    simp [logitVectorField, logitProbabilities]
  rw [hswap]
  exact hfst

theorem logitVectorField_norm_le
    (S τ ρ η γ C : ℝ) (θ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ) :
    ‖logitVectorField S τ ρ η γ C θ‖ ≤
      S * γ * (1 + |C|) := by
  apply norm_prod_le_iff.mpr
  constructor
  · simpa [Real.norm_eq_abs] using
      logitVectorField_fst_abs_le S τ ρ η γ C θ
        hS hτ hτ1 hρ hρ1 hη hη1 hγ
  · simpa [Real.norm_eq_abs] using
      logitVectorField_snd_abs_le S τ ρ η γ C θ
        hS hτ hτ1 hρ hρ1 hη hη1 hγ

theorem logitVectorField_bounded
    (S τ ρ η γ C : ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ) :
    ∃ B : ℝ, ∀ θ : ℝ × ℝ,
      ‖logitVectorField S τ ρ η γ C θ‖ ≤ B := by
  exact ⟨S * γ * (1 + |C|), fun θ =>
    logitVectorField_norm_le S τ ρ η γ C θ
      hS hτ hτ1 hρ hρ1 hη hη1 hγ⟩

private theorem modelIncentive_pair_contDiffAt_top
    (τ ρ η γ C : ℝ) (p : ℝ × ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hx : 0 < p.1) (hx1 : p.1 < 1)
    (hy : 0 < p.2) (hy1 : p.2 < 1) :
    ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ => modelIncentive τ ρ η γ C q.1 q.2) p := by
  have hq1 := Q1_pos ρ η p.1 p.2 hρ hη hx hx1 hy hy1
  have hq2 := Q2_pos ρ η p.1 p.2 hρ hη hx hx1 hy hy1
  have hq3 := Q3_pos ρ η p.1 p.2 hρ hx hx1 hy hy1
  have hxy : 0 < p.1 * p.2 := mul_pos hx hy
  have hQ1 : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => Q1 ρ η q.1 q.2) p := by
    unfold Q1
    fun_prop
  have hQ2 : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => Q2 ρ η q.1 q.2) p := by
    unfold Q2
    fun_prop
  have hQ3 : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => Q3 ρ η q.1 q.2) p := by
    unfold Q3
    fun_prop
  have hpow1 : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ => Real.rpow (Q1 ρ η q.1 q.2) (γ - 1)) p := by
    have hpow : ContDiffAt ℝ ⊤
        (fun t : ℝ => t ^ (γ - 1)) (Q1 ρ η p.1 p.2) :=
      Real.contDiffAt_rpow_const_of_ne (x := Q1 ρ η p.1 p.2)
        (p := γ - 1) (n := ⊤) hq1.ne'
    convert hpow.comp p hQ1 using 1 <;> rfl
  have hpow2 : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ => Real.rpow (Q2 ρ η q.1 q.2) (γ - 1)) p := by
    have hpow : ContDiffAt ℝ ⊤
        (fun t : ℝ => t ^ (γ - 1)) (Q2 ρ η p.1 p.2) :=
      Real.contDiffAt_rpow_const_of_ne (x := Q2 ρ η p.1 p.2)
        (p := γ - 1) (n := ⊤) hq2.ne'
    convert hpow.comp p hQ2 using 1 <;> rfl
  have hpow3 : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ => Real.rpow (Q3 ρ η q.1 q.2) (γ - 1)) p := by
    have hpow : ContDiffAt ℝ ⊤
        (fun t : ℝ => t ^ (γ - 1)) (Q3 ρ η p.1 p.2) :=
      Real.contDiffAt_rpow_const_of_ne (x := Q3 ρ η p.1 p.2)
        (p := γ - 1) (n := ⊤) hq3.ne'
    convert hpow.comp p hQ3 using 1 <;> rfl
  have hxyfun : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => q.1 * q.2) p := by
    fun_prop
  have hpowxy : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ => Real.rpow (q.1 * q.2) (γ - 1)) p := by
    have hpow : ContDiffAt ℝ ⊤
        (fun t : ℝ => t ^ (γ - 1)) (p.1 * p.2) :=
      Real.contDiffAt_rpow_const_of_ne (x := p.1 * p.2)
        (p := γ - 1) (n := ⊤) hxy.ne'
    convert hpow.comp p hxyfun using 1 <;> rfl
  have hd1 : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => dQ1Own ρ η q.2) p := by
    unfold dQ1Own
    fun_prop
  have hd2 : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => dQ2Own ρ η q.2) p := by
    unfold dQ2Own
    fun_prop
  have hd3 : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => dQ3Own ρ q.2) p := by
    unfold dQ3Own
    fun_prop
  have hterm1 : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ =>
        τ * Real.rpow (Q1 ρ η q.1 q.2) (γ - 1) * dQ1Own ρ η q.2) p := by
    exact (contDiffAt_const.mul hpow1).mul hd1
  have hterm2 : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ =>
        (1 - 2 * τ) * Real.rpow (Q2 ρ η q.1 q.2) (γ - 1) *
          dQ2Own ρ η q.2) p := by
    exact (contDiffAt_const.mul hpow2).mul hd2
  have hterm3 : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ =>
        τ * Real.rpow (Q3 ρ η q.1 q.2) (γ - 1) * dQ3Own ρ q.2) p := by
    exact (contDiffAt_const.mul hpow3).mul hd3
  have hrisk : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ =>
        C * γ * Real.rpow ρ γ * Real.rpow (q.1 * q.2) (γ - 1) * q.2) p := by
    have hconst : ContDiffAt ℝ ⊤
        (fun _ : ℝ × ℝ => C * γ * Real.rpow ρ γ) p := contDiffAt_const
    have hcoord : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => q.2) p := by
      fun_prop
    exact (hconst.mul hpowxy).mul hcoord
  have hγconst : ContDiffAt ℝ ⊤ (fun _ : ℝ × ℝ => γ) p :=
    contDiffAt_const
  have hweighted := hγconst.mul ((hterm1.add hterm2).add hterm3)
  unfold modelIncentive modelPayoffSlope
  exact hweighted.add hrisk

private theorem logitVectorField_contDiffAt_top
    (S τ ρ η γ C : ℝ) (θ : ℝ × ℝ)
    (hρ : 0 < ρ) (hη : 0 ≤ η) :
    ContDiffAt ℝ ⊤ (logitVectorField S τ ρ η γ C) θ := by
  have hxy := logitProbabilities_mem_openSquare θ
  have hx := hxy.1.1
  have hx1 := hxy.1.2
  have hy := hxy.2.1
  have hy1 := hxy.2.2
  have hsigmoid : ContDiffAt ℝ ⊤ Real.sigmoid θ.1 :=
    contDiff_sigmoid.contDiffAt
  have hxmap : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ => Real.sigmoid q.1) θ := by
    exact hsigmoid.comp θ contDiffAt_fst
  have hymap : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ => Real.sigmoid q.2) θ := by
    exact (contDiff_sigmoid.contDiffAt (x := θ.2)).comp θ contDiffAt_snd
  have hprob : ContDiffAt ℝ ⊤ logitProbabilities θ := by
    unfold logitProbabilities
    exact hxmap.prodMk hymap
  have hmodel :
      ContDiffAt ℝ ⊤
        (fun p : ℝ × ℝ => modelIncentive τ ρ η γ C p.1 p.2)
        (logitProbabilities θ) :=
    modelIncentive_pair_contDiffAt_top τ ρ η γ C (logitProbabilities θ)
      hρ hη hx hx1 hy hy1
  have hmodelComp := hmodel.comp θ hprob
  have hfst : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ =>
        S * Real.sigmoid q.1 * (1 - Real.sigmoid q.1) *
          modelIncentive τ ρ η γ C (Real.sigmoid q.1) (Real.sigmoid q.2)) θ := by
    have hfactor : ContDiffAt ℝ ⊤
        (fun q : ℝ × ℝ =>
          S * Real.sigmoid q.1 * (1 - Real.sigmoid q.1)) θ := by
      exact (contDiffAt_const.mul hxmap).mul
        (contDiffAt_const.sub hxmap)
    have hmodel' :
        ContDiffAt ℝ ⊤
          (fun q : ℝ × ℝ =>
            modelIncentive τ ρ η γ C (Real.sigmoid q.1) (Real.sigmoid q.2)) θ := by
      convert hmodelComp using 1 <;> rfl
    exact hfactor.mul hmodel'
  have hsnd : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ =>
        S * Real.sigmoid q.2 * (1 - Real.sigmoid q.2) *
          modelIncentive τ ρ η γ C (Real.sigmoid q.2) (Real.sigmoid q.1)) θ := by
    have hfactor : ContDiffAt ℝ ⊤
        (fun q : ℝ × ℝ =>
          S * Real.sigmoid q.2 * (1 - Real.sigmoid q.2)) θ := by
      exact (contDiffAt_const.mul hymap).mul
        (contDiffAt_const.sub hymap)
    have hmodel' :
        ContDiffAt ℝ ⊤
          (fun q : ℝ × ℝ =>
            modelIncentive τ ρ η γ C (Real.sigmoid q.2) (Real.sigmoid q.1)) θ := by
      have hmodelSwap :
          ContDiffAt ℝ ⊤
            (fun p : ℝ × ℝ => modelIncentive τ ρ η γ C p.1 p.2)
            ((logitProbabilities θ).2, (logitProbabilities θ).1) :=
        modelIncentive_pair_contDiffAt_top τ ρ η γ C
          ((logitProbabilities θ).2, (logitProbabilities θ).1)
          hρ hη hy hy1 hx hx1
      have hprobSwap : ContDiffAt ℝ ⊤
          (fun q : ℝ × ℝ => (Real.sigmoid q.2, Real.sigmoid q.1)) θ := by
        exact hymap.prodMk hxmap
      have hmodelSwapComp := hmodelSwap.comp θ hprobSwap
      convert hmodelSwapComp using 1 <;> rfl
    exact hfactor.mul hmodel'
  change ContDiffAt ℝ ⊤
    (fun q : ℝ × ℝ =>
      (S * Real.sigmoid q.1 * (1 - Real.sigmoid q.1) *
          modelIncentive τ ρ η γ C (Real.sigmoid q.1) (Real.sigmoid q.2),
        S * Real.sigmoid q.2 * (1 - Real.sigmoid q.2) *
          modelIncentive τ ρ η γ C (Real.sigmoid q.2) (Real.sigmoid q.1))) θ
  exact hfst.prodMk hsnd

theorem logitVectorField_contDiff
    (S τ ρ η γ C : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η) :
    ContDiff ℝ 2 (logitVectorField S τ ρ η γ C) := by
  apply contDiff_iff_contDiffAt.mpr
  intro θ
  exact (logitVectorField_contDiffAt_top S τ ρ η γ C θ hρ hη).of_le
    (by norm_num)

theorem exists_logitSolutionOn_Icc
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ) (T : ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ) (hT : 0 ≤ T) :
    ∃ θ : ℝ → ℝ × ℝ,
      θ 0 = θ₀ ∧
      ∀ t ∈ Icc 0 T,
        HasDerivWithinAt θ
          (logitVectorField S τ ρ η γ C (θ t)) (Icc 0 T) t := by
  let B : ℝ := S * γ * (1 + |C|)
  have hB : 0 ≤ B := by positivity
  let L : NNReal := ⟨B, hB⟩
  let R : ℝ := B * T + 1
  have hR : 0 ≤ R := by positivity
  let A : NNReal := ⟨R, hR⟩
  have hfield := logitVectorField_contDiff S τ ρ η γ C hρ hη
  have hfieldOn :
      ContDiffOn ℝ 2 (logitVectorField S τ ρ η γ C)
        (Metric.closedBall θ₀ (A : ℝ)) :=
    (contDiffOn_univ.mpr hfield).mono (subset_univ _)
  obtain ⟨K, hK⟩ := hfieldOn.exists_lipschitzOnWith
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    (convex_closedBall θ₀ (A : ℝ))
    (isCompact_closedBall θ₀ (A : ℝ))
  have hbound (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall θ₀ (A : ℝ)) :
      ‖logitVectorField S τ ρ η γ C x‖ ≤ (L : ℝ) := by
    have hb := logitVectorField_norm_le S τ ρ η γ C x
      hS hτ hτ1 hρ hρ1 hη hη1 hγ
    change ‖logitVectorField S τ ρ η γ C x‖ ≤ B
    exact hb
  have htime : (L : ℝ) * max (T - 0) (0 - 0) ≤ (A : ℝ) - 0 := by
    simp only [sub_zero, max_eq_left hT]
    change B * T ≤ B * T + 1
    linarith
  have hPL :
      IsPicardLindelof (fun _ : ℝ => logitVectorField S τ ρ η γ C)
        (tmin := 0) (tmax := T)
        ⟨0, by simp [hT]⟩ θ₀ A 0 L K :=
    IsPicardLindelof.of_time_independent hbound hK htime
  obtain ⟨θ, hθ₀, hθ⟩ :=
    hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨θ, hθ₀, hθ⟩

private theorem hasDerivWithinAt_Icc_to_Ici
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {t T : ℝ}
    (ht : t ∈ Ico 0 T)
    (h : HasDerivWithinAt f v (Icc 0 T) t) :
    HasDerivWithinAt f v (Ici t) t := by
  by_cases ht0 : t = 0
  · subst t
    apply h.mono_of_mem_nhdsWithin
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iio T, Iio_mem_nhds ht.2, ?_⟩
    intro x hx
    rcases hx.2 with hpos | heq
    · exact ⟨le_of_lt hpos, le_of_lt hx.1⟩
    · subst x
      exact ⟨le_rfl, le_of_lt ht.2⟩
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    exact h.hasDerivAt (Icc_mem_nhds htpos ht.2) |>.hasDerivWithinAt

private theorem logitSolutionOn_Icc_lipschitz
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ) (T : ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (θ : ℝ → ℝ × ℝ)
    (hθ : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt θ (logitVectorField S τ ρ η γ C (θ t)) (Icc 0 T) t) :
    LipschitzOnWith
      ⟨S * γ * (1 + |C|), by positivity⟩ θ (Icc 0 T) := by
  apply Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc 0 T)
  · exact hθ
  · intro t ht
    have hb := logitVectorField_norm_le S τ ρ η γ C (θ t)
      hS hτ hτ1 hρ hρ1 hη hη1 hγ
    exact_mod_cast hb

private theorem logitSolutionOn_Icc_mem_ball
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ) (T : ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (θ : ℝ → ℝ × ℝ) (hθ₀ : θ 0 = θ₀)
    (hθ : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt θ (logitVectorField S τ ρ η γ C (θ t)) (Icc 0 T) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    θ t ∈ Metric.closedBall θ₀
      (S * γ * (1 + |C|) * T + 1) := by
  let L : NNReal := ⟨S * γ * (1 + |C|), by positivity⟩
  have hLip := logitSolutionOn_Icc_lipschitz S τ ρ η γ C θ₀ T
    hS hτ hτ1 hρ hρ1 hη hη1 hγ θ hθ
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hB : 0 ≤ S * γ * (1 + |C|) := by positivity
  have hdist :
      dist (θ t) θ₀ ≤ S * γ * (1 + |C|) * T := by
    calc
      dist (θ t) θ₀ = dist (θ t) (θ 0) := by rw [hθ₀]
      _ ≤ (L : ℝ) * dist t 0 := hLip.dist_le_mul t ht 0 hzero
      _ = S * γ * (1 + |C|) * t := by
        change (S * γ * (1 + |C|)) * dist t 0 =
          S * γ * (1 + |C|) * t
        simp [Real.dist_eq, abs_of_nonneg ht.1]
      _ ≤ S * γ * (1 + |C|) * T :=
        mul_le_mul_of_nonneg_left ht.2 hB
  change dist (θ t) θ₀ ≤
    S * γ * (1 + |C|) * T + 1
  linarith

theorem logitODEOn_Icc_unique
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ) (T : ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (θ ψ : ℝ → ℝ × ℝ)
    (hθ₀ : θ 0 = θ₀) (hψ₀ : ψ 0 = θ₀)
    (hθ : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt θ
        (logitVectorField S τ ρ η γ C (θ t)) (Icc 0 T) t)
    (hψ : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt ψ
        (logitVectorField S τ ρ η γ C (ψ t)) (Icc 0 T) t) :
    EqOn θ ψ (Icc 0 T) := by
  let R : ℝ := S * γ * (1 + |C|) * T + 1
  let ball : Set (ℝ × ℝ) := Metric.closedBall θ₀ R
  have hfield := logitVectorField_contDiff S τ ρ η γ C hρ hη
  have hfieldOn : ContDiffOn ℝ 2 (logitVectorField S τ ρ η γ C) ball := by
    exact (contDiffOn_univ.mpr hfield).mono (subset_univ _)
  obtain ⟨K, hK⟩ := hfieldOn.exists_lipschitzOnWith
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    (convex_closedBall θ₀ R)
    (isCompact_closedBall θ₀ R)
  have hLipθ := logitSolutionOn_Icc_lipschitz S τ ρ η γ C θ₀ T
    hS hτ hτ1 hρ hρ1 hη hη1 hγ θ hθ
  have hLipψ := logitSolutionOn_Icc_lipschitz S τ ρ η γ C θ₀ T
    hS hτ hτ1 hρ hρ1 hη hη1 hγ ψ hψ
  have hθcont : ContinuousOn θ (Icc 0 T) := hLipθ.continuousOn
  have hψcont : ContinuousOn ψ (Icc 0 T) := hLipψ.continuousOn
  have hθderiv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt θ
        (logitVectorField S τ ρ η γ C (θ t)) (Ici t) t := by
    intro t ht
    exact hasDerivWithinAt_Icc_to_Ici ht
      (hθ t ⟨ht.1, le_of_lt ht.2⟩)
  have hψderiv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt ψ
        (logitVectorField S τ ρ η γ C (ψ t)) (Ici t) t := by
    intro t ht
    exact hasDerivWithinAt_Icc_to_Ici ht
      (hψ t ⟨ht.1, le_of_lt ht.2⟩)
  have hθmem : ∀ t ∈ Ico 0 T, θ t ∈ ball := by
    intro t ht
    exact logitSolutionOn_Icc_mem_ball S τ ρ η γ C θ₀ T
      hS hτ hτ1 hρ hρ1 hη hη1 hγ θ hθ₀ hθ t
      ⟨ht.1, le_of_lt ht.2⟩
  have hψmem : ∀ t ∈ Ico 0 T, ψ t ∈ ball := by
    intro t ht
    exact logitSolutionOn_Icc_mem_ball S τ ρ η γ C θ₀ T
      hS hτ hτ1 hρ hρ1 hη hη1 hγ ψ hψ₀ hψ t
      ⟨ht.1, le_of_lt ht.2⟩
  exact ODE_solution_unique_of_mem_Icc_right
    (fun _ _ => hK) hθcont hθderiv hθmem hψcont hψderiv hψmem
    (by simpa [hθ₀, hψ₀])

theorem existsUnique_logitSolutionOn_Icc
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ) (T : ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ) (hT : 0 ≤ T) :
    ∃ θ : ℝ → ℝ × ℝ,
      θ 0 = θ₀ ∧
      (∀ t ∈ Icc 0 T,
        HasDerivWithinAt θ
          (logitVectorField S τ ρ η γ C (θ t)) (Icc 0 T) t) ∧
      ∀ ψ : ℝ → ℝ × ℝ,
        ψ 0 = θ₀ →
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt ψ
            (logitVectorField S τ ρ η γ C (ψ t)) (Icc 0 T) t) →
        EqOn θ ψ (Icc 0 T) := by
  obtain ⟨θ, hθ₀, hθ⟩ := exists_logitSolutionOn_Icc
    S τ ρ η γ C θ₀ T hS hτ hτ1 hρ hρ1 hη hη1 hγ hT
  refine ⟨θ, hθ₀, hθ, ?_⟩
  intro ψ hψ₀ hψ
  exact logitODEOn_Icc_unique S τ ρ η γ C θ₀ T
    hS hτ hτ1 hρ hρ1 hη hη1 hγ θ ψ hθ₀ hψ₀ hθ hψ

noncomputable def chosenLogitSolutionOnIcc
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ) (T : ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ) (hT : 0 ≤ T) :
    ℝ → ℝ × ℝ :=
  Classical.choose (exists_logitSolutionOn_Icc
    S τ ρ η γ C θ₀ T hS hτ hτ1 hρ hρ1 hη hη1 hγ hT)

theorem chosenLogitSolutionOnIcc_spec
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ) (T : ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ) (hT : 0 ≤ T) :
    let θ := chosenLogitSolutionOnIcc
      S τ ρ η γ C θ₀ T hS hτ hτ1 hρ hρ1 hη hη1 hγ hT
    θ 0 = θ₀ ∧
      ∀ t ∈ Icc 0 T,
        HasDerivWithinAt θ
          (logitVectorField S τ ρ η γ C (θ t)) (Icc 0 T) t := by
  dsimp [chosenLogitSolutionOnIcc]
  exact Classical.choose_spec (exists_logitSolutionOn_Icc
    S τ ρ η γ C θ₀ T hS hτ hτ1 hρ hρ1 hη hη1 hγ hT)

theorem chosenLogitSolutions_agree_at
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (T U t : ℝ) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (ht₀ : 0 ≤ t) (htT : t ≤ T) (htU : t ≤ U) :
    chosenLogitSolutionOnIcc S τ ρ η γ C θ₀ T
      hS hτ hτ1 hρ hρ1 hη hη1 hγ hT t =
    chosenLogitSolutionOnIcc S τ ρ η γ C θ₀ U
      hS hτ hτ1 hρ hρ1 hη hη1 hγ hU t := by
  let V := min T U
  have hV : 0 ≤ V := le_min hT hU
  have hθT := chosenLogitSolutionOnIcc_spec
    S τ ρ η γ C θ₀ T hS hτ hτ1 hρ hρ1 hη hη1 hγ hT
  have hθU := chosenLogitSolutionOnIcc_spec
    S τ ρ η γ C θ₀ U hS hτ hτ1 hρ hρ1 hη hη1 hγ hU
  have hT_on_V : ∀ s ∈ Icc 0 V,
      HasDerivWithinAt
        (chosenLogitSolutionOnIcc S τ ρ η γ C θ₀ T
          hS hτ hτ1 hρ hρ1 hη hη1 hγ hT)
        (logitVectorField S τ ρ η γ C
          (chosenLogitSolutionOnIcc S τ ρ η γ C θ₀ T
            hS hτ hτ1 hρ hρ1 hη hη1 hγ hT s)) (Icc 0 V) s := by
    intro s hs
    exact (hθT.2 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).mono
      (Icc_subset_Icc le_rfl (min_le_left _ _))
  have hU_on_V : ∀ s ∈ Icc 0 V,
      HasDerivWithinAt
        (chosenLogitSolutionOnIcc S τ ρ η γ C θ₀ U
          hS hτ hτ1 hρ hρ1 hη hη1 hγ hU)
        (logitVectorField S τ ρ η γ C
          (chosenLogitSolutionOnIcc S τ ρ η γ C θ₀ U
            hS hτ hτ1 hρ hρ1 hη hη1 hγ hU s)) (Icc 0 V) s := by
    intro s hs
    exact (hθU.2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).mono
      (Icc_subset_Icc le_rfl (min_le_right _ _))
  have heq := logitODEOn_Icc_unique S τ ρ η γ C θ₀ V
    hS hτ hτ1 hρ hρ1 hη hη1 hγ
    (chosenLogitSolutionOnIcc S τ ρ η γ C θ₀ T
      hS hτ hτ1 hρ hρ1 hη hη1 hγ hT)
    (chosenLogitSolutionOnIcc S τ ρ η γ C θ₀ U
      hS hτ hτ1 hρ hρ1 hη hη1 hγ hU)
    hθT.1 hθU.1 hT_on_V hU_on_V
  exact heq ⟨ht₀, le_min htT htU⟩

noncomputable def globalLogitTrajectory
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ) :
    ℝ → ℝ × ℝ :=
  fun t => if ht : 0 ≤ t then
    chosenLogitSolutionOnIcc S τ ρ η γ C θ₀ (t + 1)
      hS hτ hτ1 hρ hρ1 hη hη1 hγ (by linarith) t
  else θ₀

theorem globalLogitTrajectory_initial
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ) :
    globalLogitTrajectory S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ 0 = θ₀ := by
  have hspec := chosenLogitSolutionOnIcc_spec
    S τ ρ η γ C θ₀ 1 hS hτ hτ1 hρ hρ1 hη hη1 hγ (by norm_num)
  simpa [globalLogitTrajectory] using hspec.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem globalLogitTrajectory_hasDerivWithinAt
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt
      (globalLogitTrajectory S τ ρ η γ C θ₀
        hS hτ hτ1 hρ hρ1 hη hη1 hγ)
      (logitVectorField S τ ρ η γ C
        (globalLogitTrajectory S τ ρ η γ C θ₀
          hS hτ hτ1 hρ hρ1 hη hη1 hγ t))
      (Ici t) t := by
  let ψ := chosenLogitSolutionOnIcc S τ ρ η γ C θ₀ (t + 1)
    hS hτ hτ1 hρ hρ1 hη hη1 hγ (by linarith)
  have hψ := chosenLogitSolutionOnIcc_spec
    S τ ρ η γ C θ₀ (t + 1) hS hτ hτ1 hρ hρ1 hη hη1 hγ (by linarith)
  have htIco : t ∈ Ico 0 (t + 1) := ⟨ht, by linarith⟩
  have hderiv := hasDerivWithinAt_Icc_to_Ici htIco
    (hψ.2 t ⟨ht, le_of_lt (by linarith)⟩)
  have hpoint :
      globalLogitTrajectory S τ ρ η γ C θ₀
        hS hτ hτ1 hρ hρ1 hη hη1 hγ t = ψ t := by
    change globalLogitTrajectory S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ t = ψ t
    rw [globalLogitTrajectory, dif_pos ht]
  have hevent : globalLogitTrajectory S τ ρ η γ C θ₀
        hS hτ hτ1 hρ hρ1 hη hη1 hγ
      =ᶠ[𝓝[Ici t] t] ψ := by
    change {s | globalLogitTrajectory S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ s = ψ s} ∈ 𝓝[Ici t] t
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iio (t + 1), Iio_mem_nhds (by linarith), ?_⟩
    intro s hs
    have hs0 : 0 ≤ s := by
      rcases hs.2 with hts | hts
      · exact ht.trans hts.le
      · simpa [hts] using ht
    have hts : s ≤ t + 1 := le_of_lt hs.1
    have hsU : 0 ≤ s + 1 := by linarith
    have hsU_le : s ≤ s + 1 := by linarith
    have hagree := chosenLogitSolutions_agree_at
      S τ ρ η γ C θ₀ hS hτ hτ1 hρ hρ1 hη hη1 hγ
      (s + 1) (t + 1) s hsU (by linarith) hs0 hsU_le hts
    change globalLogitTrajectory S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ s = ψ s
    rw [globalLogitTrajectory, dif_pos hs0]
    exact hagree
  rw [hpoint]
  exact hderiv.congr_of_eventuallyEq hevent hpoint

theorem globalLogitTrajectory_eq_chosen_on_Icc
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (T t : ℝ) (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) :
    globalLogitTrajectory S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ t =
    chosenLogitSolutionOnIcc S τ ρ η γ C θ₀ T
      hS hτ hτ1 hρ hρ1 hη hη1 hγ hT t := by
  have hU : 0 ≤ t + 1 := by linarith [ht.1]
  have htu : t ≤ t + 1 := by linarith
  rw [globalLogitTrajectory, dif_pos ht.1]
  exact chosenLogitSolutions_agree_at
    S τ ρ η γ C θ₀ hS hτ hτ1 hρ hρ1 hη hη1 hγ
    (t + 1) T t hU hT ht.1 htu ht.2

theorem globalLogitTrajectory_solvesOn_Icc
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (T : ℝ) (hT : 0 ≤ T) :
    globalLogitTrajectory S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ 0 = θ₀ ∧
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt
        (globalLogitTrajectory S τ ρ η γ C θ₀
          hS hτ hτ1 hρ hρ1 hη hη1 hγ)
        (logitVectorField S τ ρ η γ C
          (globalLogitTrajectory S τ ρ η γ C θ₀
            hS hτ hτ1 hρ hρ1 hη hη1 hγ t))
        (Icc 0 T) t := by
  constructor
  · exact globalLogitTrajectory_initial S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ
  · intro t ht
    have hψ := chosenLogitSolutionOnIcc_spec
      S τ ρ η γ C θ₀ T hS hτ hτ1 hρ hρ1 hη hη1 hγ hT
    have heq : ∀ s ∈ Icc 0 T,
        globalLogitTrajectory S τ ρ η γ C θ₀
          hS hτ hτ1 hρ hρ1 hη hη1 hγ s =
        chosenLogitSolutionOnIcc S τ ρ η γ C θ₀ T
          hS hτ hτ1 hρ hρ1 hη hη1 hγ hT s := by
      intro s hs
      exact globalLogitTrajectory_eq_chosen_on_Icc
        S τ ρ η γ C θ₀ hS hτ hτ1 hρ hρ1 hη hη1 hγ T s hT hs
    have hderiv := (hψ.2 t ht).congr
      (fun s hs => heq s hs) (heq t ht)
    simpa [heq t ht] using hderiv

theorem globalLogitTrajectory_uniqueOn_Icc
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (T : ℝ) (hT : 0 ≤ T) (ψ : ℝ → ℝ × ℝ)
    (hψ₀ : ψ 0 = θ₀)
    (hψ : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt ψ
        (logitVectorField S τ ρ η γ C (ψ t)) (Icc 0 T) t) :
    EqOn
      (globalLogitTrajectory S τ ρ η γ C θ₀
        hS hτ hτ1 hρ hρ1 hη hη1 hγ)
      ψ (Icc 0 T) := by
  have hglob := globalLogitTrajectory_solvesOn_Icc
    S τ ρ η γ C θ₀ hS hτ hτ1 hρ hρ1 hη hη1 hγ T hT
  exact logitODEOn_Icc_unique S τ ρ η γ C θ₀ T
    hS hτ hτ1 hρ hρ1 hη hη1 hγ
    (globalLogitTrajectory S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ) ψ
    hglob.1 hψ₀ hglob.2 hψ

noncomputable def globalPlanarTrajectory
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ) :
    ℝ → ℝ × ℝ :=
  fun t => logitProbabilities
    (globalLogitTrajectory S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ t)

theorem globalPlanarTrajectory_initial
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ) :
    globalPlanarTrajectory S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ 0 = logitProbabilities θ₀ := by
  simp [globalPlanarTrajectory, globalLogitTrajectory_initial,
    hS, hτ, hτ1, hρ, hρ1, hη, hη1, hγ]

theorem globalPlanarTrajectory_mem_openSquare
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (t : ℝ) :
    (globalPlanarTrajectory S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ t).1 ∈ Set.Ioo 0 1 ∧
    (globalPlanarTrajectory S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ t).2 ∈ Set.Ioo 0 1 := by
  exact logitProbabilities_mem_openSquare
    (globalLogitTrajectory S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ t)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem globalPlanarTrajectory_solvesOn_Icc
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (T : ℝ) (hT : 0 ≤ T) :
    globalPlanarTrajectory S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ 0 = logitProbabilities θ₀ ∧
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt
        (globalPlanarTrajectory S τ ρ η γ C θ₀
          hS hτ hτ1 hρ hρ1 hη hη1 hγ)
        (planarVectorField S τ ρ η γ C
          (globalPlanarTrajectory S τ ρ η γ C θ₀
            hS hτ hτ1 hρ hρ1 hη hη1 hγ t).1
          (globalPlanarTrajectory S τ ρ η γ C θ₀
            hS hτ hτ1 hρ hρ1 hη hη1 hγ t).2)
        (Icc 0 T) t := by
  constructor
  · exact globalPlanarTrajectory_initial S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ
  · intro t ht
    let θ := globalLogitTrajectory S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ
    have hθ := globalLogitTrajectory_solvesOn_Icc
      S τ ρ η γ C θ₀ hS hτ hτ1 hρ hρ1 hη hη1 hγ T hT
    have hθt := hθ.2 t ht
    have hfstRaw := (Real.hasDerivAt_sigmoid (θ t).1).hasDerivWithinAt.comp
      t hθt.fst (fun _ _ => mem_univ _)
    have hsndRaw := (Real.hasDerivAt_sigmoid (θ t).2).hasDerivWithinAt.comp
      t hθt.snd (fun _ _ => mem_univ _)
    have hfst : HasDerivWithinAt
        (fun s => Real.sigmoid (θ s).1)
        (planarVectorField S τ ρ η γ C
          (Real.sigmoid (θ t).1) (Real.sigmoid (θ t).2)).1
        (Icc 0 T) t := by
      apply hfstRaw.congr_deriv
      simp [logitVectorField, logitProbabilities, planarVectorField]
      ring
    have hsnd : HasDerivWithinAt
        (fun s => Real.sigmoid (θ s).2)
        (planarVectorField S τ ρ η γ C
          (Real.sigmoid (θ t).1) (Real.sigmoid (θ t).2)).2
        (Icc 0 T) t := by
      apply hsndRaw.congr_deriv
      simp [logitVectorField, logitProbabilities, planarVectorField]
      ring
    change HasDerivWithinAt
      (fun s => (Real.sigmoid (θ s).1, Real.sigmoid (θ s).2))
      (planarVectorField S τ ρ η γ C
        (Real.sigmoid (θ t).1) (Real.sigmoid (θ t).2)) (Icc 0 T) t
    exact hfst.prodMk hsnd

/-- At a strictly positive time, the within-interval derivative supplied by
the forward global trajectory is an ordinary derivative: the time is an
interior point of a larger forward interval. No two-sided derivative at
time zero is asserted. -/
theorem globalPlanarTrajectory_hasDerivAt_of_pos
    (S τ ρ η γ C : ℝ) (θ₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt
      (globalPlanarTrajectory S τ ρ η γ C θ₀
        hS hτ hτ1 hρ hρ1 hη hη1 hγ)
      (planarVectorField S τ ρ η γ C
        (globalPlanarTrajectory S τ ρ η γ C θ₀
          hS hτ hτ1 hρ hρ1 hη hη1 hγ t).1
        (globalPlanarTrajectory S τ ρ η γ C θ₀
          hS hτ hτ1 hρ hρ1 hη hη1 hγ t).2) t := by
  have hT : 0 ≤ t + 1 := by linarith
  have hsolves := globalPlanarTrajectory_solvesOn_Icc
    S τ ρ η γ C θ₀ hS hτ hτ1 hρ hρ1 hη hη1 hγ (t + 1) hT
  have htIcc : t ∈ Icc 0 (t + 1) :=
    ⟨le_of_lt ht, le_of_lt (by linarith)⟩
  have hwithin := hsolves.2 t htIcc
  exact hwithin.hasDerivAt (Icc_mem_nhds ht (by linarith))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem planarSolution_logitCoordinates
    (S τ ρ η γ C : ℝ) (p : ℝ → ℝ × ℝ) (T : ℝ)
    (hopen : ∀ t ∈ Icc 0 T,
      (p t).1 ∈ Ioo 0 1 ∧ (p t).2 ∈ Ioo 0 1)
    (hp : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt p
        (planarVectorField S τ ρ η γ C (p t).1 (p t).2)
        (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s => probabilityLogit (p s))
        (logitVectorField S τ ρ η γ C (probabilityLogit (p t)))
        (Icc 0 T) t := by
  intro t ht
  have hp0 := hopen t ht
  have hprob := logitProbabilities_probabilityLogit (p t) hp0
  have hfstRaw := (logOdds_hasDerivAt hp0.1.1 hp0.1.2).hasDerivWithinAt.comp
    t (hp t ht).fst (fun _ _ => mem_univ _)
  have hsndRaw := (logOdds_hasDerivAt hp0.2.1 hp0.2.2).hasDerivWithinAt.comp
    t (hp t ht).snd (fun _ _ => mem_univ _)
  have hfst : HasDerivWithinAt
      (fun s => logOdds (p s).1)
      (logitVectorField S τ ρ η γ C (probabilityLogit (p t))).1
      (Icc 0 T) t := by
    apply hfstRaw.congr_deriv
    simp [logitVectorField, hprob, planarVectorField]
    field_simp [ne_of_gt hp0.1.1, ne_of_gt (sub_pos.mpr hp0.1.2)]
  have hsnd : HasDerivWithinAt
      (fun s => logOdds (p s).2)
      (logitVectorField S τ ρ η γ C (probabilityLogit (p t))).2
      (Icc 0 T) t := by
    apply hsndRaw.congr_deriv
    simp [logitVectorField, hprob, planarVectorField]
    field_simp [ne_of_gt hp0.2.1, ne_of_gt (sub_pos.mpr hp0.2.2)]
  change HasDerivWithinAt
    (fun s => (logOdds (p s).1, logOdds (p s).2))
    (logitVectorField S τ ρ η γ C (probabilityLogit (p t)))
    (Icc 0 T) t
  exact hfst.prodMk hsnd

theorem globalPlanarTrajectory_uniqueOn_Icc
    (S τ ρ η γ C : ℝ) (p₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (hp₀ : p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1)
    (T : ℝ) (hT : 0 ≤ T) (p : ℝ → ℝ × ℝ)
    (hpInitial : p 0 = p₀)
    (hopen : ∀ t ∈ Icc 0 T,
      (p t).1 ∈ Ioo 0 1 ∧ (p t).2 ∈ Ioo 0 1)
    (hp : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt p
        (planarVectorField S τ ρ η γ C (p t).1 (p t).2)
        (Icc 0 T) t) :
    EqOn
      (globalPlanarTrajectory S τ ρ η γ C (probabilityLogit p₀)
        hS hτ hτ1 hρ hρ1 hη hη1 hγ)
      p (Icc 0 T) := by
  let ψ := fun t => probabilityLogit (p t)
  have hψ0 : ψ 0 = probabilityLogit p₀ := by
    simp [ψ, hpInitial]
  have hψ := planarSolution_logitCoordinates S τ ρ η γ C p T hopen hp
  have hlogitEq := globalLogitTrajectory_uniqueOn_Icc
    S τ ρ η γ C (probabilityLogit p₀)
    hS hτ hτ1 hρ hρ1 hη hη1 hγ T hT ψ hψ0 hψ
  intro t ht
  have hprob := logitProbabilities_probabilityLogit (p t) (hopen t ht)
  have hEq := hlogitEq ht
  have hEq' := congrArg logitProbabilities hEq
  simpa [globalPlanarTrajectory, ψ, hprob] using hEq'

theorem exists_globalPlanarTrajectory_for_initial
    (S τ ρ η γ C : ℝ) (p₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (hp₀ : p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1) :
    ∃ p : ℝ → ℝ × ℝ,
      p 0 = p₀ ∧
      (∀ t, (p t).1 ∈ Ioo 0 1 ∧ (p t).2 ∈ Ioo 0 1) ∧
      ∀ T, 0 ≤ T → ∀ t ∈ Icc 0 T,
        HasDerivWithinAt p
          (planarVectorField S τ ρ η γ C (p t).1 (p t).2)
          (Icc 0 T) t := by
  have hp₁range : p₀.1 ∈ Set.range Real.sigmoid := by
    rw [Real.range_sigmoid]
    exact hp₀.1
  have hp₂range : p₀.2 ∈ Set.range Real.sigmoid := by
    rw [Real.range_sigmoid]
    exact hp₀.2
  obtain ⟨x₀, hx₀⟩ := hp₁range
  obtain ⟨y₀, hy₀⟩ := hp₂range
  let θ₀ := (x₀, y₀)
  have hprob : logitProbabilities θ₀ = p₀ := by
    ext <;> simp [logitProbabilities, θ₀, hx₀, hy₀]
  refine ⟨globalPlanarTrajectory S τ ρ η γ C θ₀
    hS hτ hτ1 hρ hρ1 hη hη1 hγ, ?_, ?_, ?_⟩
  · rw [globalPlanarTrajectory_initial, hprob]
  · intro t
    exact globalPlanarTrajectory_mem_openSquare S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ t
  · intro T hT t ht
    exact (globalPlanarTrajectory_solvesOn_Icc S τ ρ η γ C θ₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ T hT).2 t ht

/-- The actual global probability trajectory used in Theorem 10.3, with
the perturbed parameter `C = Rτ(zbar) + eps`. -/
noncomputable def theorem103Trajectory
    (S τ ρ η γ zbar eps : ℝ) (p₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ) :
    ℝ → ℝ × ℝ :=
  globalPlanarTrajectory S τ ρ η γ
    (Rtau τ ρ η γ zbar + eps) (probabilityLogit p₀)
    hS hτ hτ1 hρ hρ1 hη hη1 hγ

/-- The manuscript's hitting set, including the nonnegative-time condition. -/
def theorem103HittingSet (p : ℝ → ℝ × ℝ) (m₁ : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ m₁ ≤ min (p t).1 (p t).2}

/-- The infimum-based first-hitting time from Theorem 10.3. As usual, the
infimum is only a meaningful hitting time once nonemptiness is established. -/
noncomputable def theorem103FirstHittingTime
    (p : ℝ → ℝ × ℝ) (m₁ : ℝ) : ℝ :=
  sInf (theorem103HittingSet p m₁)

/-- The manuscript's `Tε(p)` for the actual global trajectory. -/
noncomputable def theorem103PassageTime
    (S τ ρ η γ m₁ zbar eps : ℝ) (p₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ) : ℝ :=
  theorem103FirstHittingTime
    (theorem103Trajectory S τ ρ η γ zbar eps p₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ) m₁

theorem theorem103Trajectory_hasDerivAt_of_pos
    (S τ ρ η γ zbar eps : ℝ) (p₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt
      (theorem103Trajectory S τ ρ η γ zbar eps p₀
        hS hτ hτ1 hρ hρ1 hη hη1 hγ)
      (planarVectorField S τ ρ η γ
        (Rtau τ ρ η γ zbar + eps)
        ((theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS hτ hτ1 hρ hρ1 hη hη1 hγ t).1)
        ((theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS hτ hτ1 hρ hρ1 hη hη1 hγ t).2)) t := by
  simpa [theorem103Trajectory] using
    (globalPlanarTrajectory_hasDerivAt_of_pos S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) (probabilityLogit p₀)
      hS hτ hτ1 hρ hρ1 hη hη1 hγ t ht)

/-- The manuscript's finite-epsilon passage bound is positive on its exact
admissible radius window. This fact lets the pre-hitting argument include
the degenerate interval `B = 0` without assuming a derivative at zero. -/
theorem theorem103PassageBound_pos
    (S τ ρ η γ m₀ zbar m₁ eps r : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 < eps) (hr : 0 < r)
    (hrle : r ≤ simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) :
    0 < simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r +
      Real.pi /
        (S * diagonalAminus ρ γ zbar r *
          Real.sqrt (RtauBminus τ ρ η γ zbar r * eps)) := by
  have hrad := simpleGhostPassageRadius_spec τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  have hK0 := simpleGhostK0_pos S τ ρ η γ m₀ m₁ zbar r
    hS hτ hτ1 hρ hρ1.le hη hη1 hγ hγ1 hghost hr
    (lt_of_le_of_lt hrle hrad.2.2.1)
    (le_trans hrle hrad.2.2.2)
  have hlocal := simpleGhostLocalRadius_spec τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  rcases hlocal with ⟨hr₀, hm₀left, hm₁right, hconcave, _, _, _, _⟩
  have hrLocal : r ≤ simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost :=
    le_trans hrle hrad.2.1
  have hleft : 0 < zbar - 2 * r := by
    have hm₀left' : m₀ < zbar - 2 *
        simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
          hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost := hm₀left
    have hm₀pos : 0 < m₀ := hghost.m₀_pos
    nlinarith
  have hright : zbar + r < 1 := by
    have hm₁right' : zbar + 2 *
        simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
          hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost < m₁ := hm₁right
    have hm₁one : m₁ < 1 := hghost.m₁_lt_one
    nlinarith
  have hwindow : Icc (zbar - r) (zbar + r) ⊆ Ioo 0 1 := by
    intro u hu
    constructor <;> nlinarith [hleft, hright, hr, hu.1, hu.2]
  have hcont := RtauCurvatureMagnitude_continuousOn
    τ ρ η γ (zbar - r) (zbar + r) hρ hη hwindow
  have hnonempty : (Icc (zbar - r) (zbar + r)).Nonempty :=
    ⟨zbar, ⟨by linarith, by linarith⟩⟩
  have hcurv : ∀ u ∈ Icc (zbar - r) (zbar + r),
      0 < RtauCurvatureMagnitude τ ρ η γ u := by
    intro u hu
    have huabs : |u - zbar| ≤ r := by
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2]
    have huconcave : deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) u < 0 :=
      hconcave u (by
        have : r ≤ 2 *
            simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
              hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost := by
          nlinarith [hrLocal]
        exact le_trans huabs (by nlinarith [hrLocal]))
    unfold RtauCurvatureMagnitude
    exact abs_pos.mpr (ne_of_lt huconcave)
  have hInf : 0 < sInf
      (RtauCurvatureMagnitude τ ρ η γ ''
        Icc (zbar - r) (zbar + r)) :=
    compact_positive_sInf_image isCompact_Icc hnonempty hcont hcurv
  have hBeta : 0 < RtauBminus τ ρ η γ zbar r := by
    unfold RtauBminus
    exact mul_pos (by norm_num) hInf
  have hA := diagonalAminus_pos ρ γ zbar r hρ hγ hr hleft hright
  have hden : 0 <
      S * diagonalAminus ρ γ zbar r *
        Real.sqrt (RtauBminus τ ρ η γ zbar r * eps) := by
    positivity
  have hfrac : 0 <
      Real.pi /
        (S * diagonalAminus ρ γ zbar r *
          Real.sqrt (RtauBminus τ ρ η γ zbar r * eps)) :=
    div_pos Real.pi_pos hden
  exact add_pos hK0 hfrac

/-- For the actual trajectory, the arbitrary pre-hitting estimate follows
from the invariant lower bound on the minimum. The proof applies the
occupation estimates on `[δ,B]` for `δ>0`, where the trajectory has an
ordinary derivative, and absorbs `δ` by contradiction; it never asserts a
two-sided derivative at time zero. -/
theorem theorem103Trajectory_pre_hitting_time_bound
    (S τ ρ η γ m₀ zbar m₁ eps r : ℝ) (p₀ : ℝ × ℝ) (B : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 < eps)
    (hp₀ : p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1)
    (hB : 0 ≤ B)
    (hinvariant : ∀ t ∈ Icc 0 B,
      m₀ ≤ min
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).1
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).2)
    (hpre : ∀ t ∈ Icc 0 B,
      min
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).1
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).2 ≤ m₁)
    (hr : 0 < r)
    (hrle : r ≤ simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) :
    B ≤ simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r +
      Real.pi /
        (S * diagonalAminus ρ γ zbar r *
          Real.sqrt (RtauBminus τ ρ η γ zbar r * eps)) := by
  let bound := simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r +
    Real.pi /
      (S * diagonalAminus ρ γ zbar r *
        Real.sqrt (RtauBminus τ ρ η γ zbar r * eps))
  have hbound : 0 < bound := by
    dsimp [bound]
    exact theorem103PassageBound_pos S τ ρ η γ m₀ zbar m₁ eps r
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost hS heps hr hrle
  by_contra hle
  have hlt : bound < B := lt_of_not_ge hle
  have hBpos : 0 < B := lt_trans hbound hlt
  let δ := min (B / 2) ((B - bound) / 2)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (by linarith)
  have hδB : δ ≤ B := by
    dsimp [δ]
    have : B / 2 ≤ B := by linarith
    exact le_trans (min_le_left _ _) this
  have hδsmall : δ ≤ (B - bound) / 2 := min_le_right _ _
  have htraj : SatisfiesPlanarODEOn S τ ρ η
      γ (Rtau τ ρ η γ zbar + eps)
      (theorem103Trajectory S τ ρ η γ zbar eps p₀
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ) δ B := by
    intro t ht
    exact theorem103Trajectory_hasDerivAt_of_pos S τ ρ η γ zbar eps p₀
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t (lt_of_lt_of_le hδ ht.1)
  have hbox : ∀ t ∈ Icc δ B,
      (theorem103Trajectory S τ ρ η γ zbar eps p₀
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).1 ∈ Icc m₀ 1 ∧
      (theorem103Trajectory S τ ρ η γ zbar eps p₀
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).2 ∈ Icc m₀ 1 := by
    intro t ht
    have ht0 : t ∈ Icc 0 B := ⟨le_trans (le_of_lt hδ) ht.1, ht.2⟩
    have hm := hinvariant t ht0
    have hopen := globalPlanarTrajectory_mem_openSquare S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) (probabilityLogit p₀)
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t
    have hp : theorem103Trajectory S τ ρ η γ zbar eps p₀
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t =
        globalPlanarTrajectory S τ ρ η γ
          (Rtau τ ρ η γ zbar + eps) (probabilityLogit p₀)
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t := rfl
    rw [hp]
    exact ⟨⟨le_trans hm (min_le_left _ _), le_of_lt hopen.1.2⟩,
      ⟨le_trans hm (min_le_right _ _), le_of_lt hopen.2.2⟩⟩
  have hpre' : ∀ t ∈ Icc δ B,
      min
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).1
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).2 ≤ m₁ := by
    intro t ht
    exact hpre t ⟨le_trans (le_of_lt hδ) ht.1, ht.2⟩
  have hinterval := planarODEOn_pre_hitting_time_bound
    S τ ρ η γ m₀ zbar m₁ eps r
    (theorem103Trajectory S τ ρ η γ zbar eps p₀
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ) δ B
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost hS heps
    hδB htraj hbox hpre' hr hrle
  have htooLong : bound < B - δ := by
    dsimp [δ]
    have hsum : bound + (B - bound) / 2 ≤ B - min (B / 2) ((B - bound) / 2) := by
      have hmin : min (B / 2) ((B - bound) / 2) ≤ (B - bound) / 2 :=
        min_le_right _ _
      linarith
    linarith
  exact (not_le_of_gt htooLong) (by simpa [bound] using hinterval)

theorem theorem103HittingSet_nonempty_of_initial
    (p : ℝ → ℝ × ℝ) (m₁ : ℝ)
    (hstart : m₁ ≤ min (p 0).1 (p 0).2) :
    (theorem103HittingSet p m₁).Nonempty := by
  exact ⟨0, le_rfl, hstart⟩

theorem theorem103_zero_not_mem_of_initial_below
    (p : ℝ → ℝ × ℝ) (m₁ : ℝ)
    (hstart : min (p 0).1 (p 0).2 < m₁) :
    0 ∉ theorem103HittingSet p m₁ := by
  intro hzero
  exact (not_le_of_gt hstart) hzero.2

/-- Contradiction bridge for the manuscript's pre-hitting argument: any
uniform finite-interval estimate on intervals with no hit forces the hitting
set to be nonempty. The ODE and invariant-box hypotheses needed to establish
`hbound` remain the responsibility of the trajectory-specific argument. -/
theorem theorem103HittingSet_nonempty_of_pre_hitting_bound
    (p : ℝ → ℝ × ℝ) (m₁ C : ℝ)
    (hbound : ∀ B, 0 ≤ B →
      (∀ t ∈ Icc 0 B, min (p t).1 (p t).2 ≤ m₁) → B ≤ C) :
    (theorem103HittingSet p m₁).Nonempty := by
  by_contra hH
  have hno : ∀ t, t ∉ theorem103HittingSet p m₁ := by
    intro t ht
    exact hH ⟨t, ht⟩
  let B := max C 0 + 1
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hpre : ∀ t ∈ Icc 0 B, min (p t).1 (p t).2 ≤ m₁ := by
    intro t ht
    by_contra hgt
    exact hno t ⟨ht.1, le_of_not_ge hgt⟩
  have hBC : C < B := by
    dsimp [B]
    linarith [le_max_left C 0]
  exact (not_le_of_gt hBC) (hbound B hB hpre)

theorem theorem103Trajectory_initial
    (S τ ρ η γ zbar eps : ℝ) (p₀ : ℝ × ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (hp₀ : p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1) :
    theorem103Trajectory S τ ρ η γ zbar eps p₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ 0 = p₀ := by
  rw [theorem103Trajectory, globalPlanarTrajectory_initial]
  exact logitProbabilities_probabilityLogit p₀ hp₀

/-- Conditional actual-trajectory version of the finite-epsilon upper
bound. The only unresolved trajectory input is the stated invariant lower
bound; all other occupation, differentiability, and pre-hitting hypotheses
are discharged from the existing global trajectory results. -/
theorem theorem103PassageTime_le_of_invariant
    (S τ ρ η γ m₀ zbar m₁ eps r : ℝ) (p₀ : ℝ × ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 < eps)
    (hp₀ : p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1)
    (hinvariant : ∀ t, 0 ≤ t →
      m₀ ≤ min
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).1
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).2)
    (hr : 0 < r)
    (hrle : r ≤ simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) :
    theorem103PassageTime S τ ρ η γ m₁ zbar eps p₀
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ ≤
      simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r +
        Real.pi /
          (S * diagonalAminus ρ γ zbar r *
            Real.sqrt (RtauBminus τ ρ η γ zbar r * eps)) := by
  let p := theorem103Trajectory S τ ρ η γ zbar eps p₀
    hS.le hτ hτ1 hρ hρ1 hη hη1 hγ
  let bound := simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r +
    Real.pi /
      (S * diagonalAminus ρ γ zbar r *
        Real.sqrt (RtauBminus τ ρ η γ zbar r * eps))
  have hbound : 0 < bound := by
    dsimp [bound]
    exact theorem103PassageBound_pos S τ ρ η γ m₀ zbar m₁ eps r
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost hS heps hr hrle
  have hinvB : ∀ B, 0 ≤ B → ∀ t ∈ Icc 0 B, m₀ ≤
      min (p t).1 (p t).2 := by
    intro B hB t ht
    exact hinvariant t ht.1
  have hpreBound : ∀ B, 0 ≤ B →
      (∀ t ∈ Icc 0 B, min (p t).1 (p t).2 ≤ m₁) → B ≤ bound := by
    intro B hB hpre
    exact theorem103Trajectory_pre_hitting_time_bound
      S τ ρ η γ m₀ zbar m₁ eps r p₀ B hτ hτ1 hρ hρ1 hη hη1
      hγ hγ1 hghost hS heps hp₀ hB (hinvB B hB) hpre hr hrle
  have hH : (theorem103HittingSet p m₁).Nonempty :=
    theorem103HittingSet_nonempty_of_pre_hitting_bound p m₁ bound hpreBound
  have hbelow : BddBelow (theorem103HittingSet p m₁) :=
    ⟨0, by
      rintro t ⟨ht, _⟩
      exact ht⟩
  let T := theorem103FirstHittingTime p m₁
  have hTnonneg : 0 ≤ T := by
    apply le_csInf hH
    intro t ht
    exact ht.1
  by_contra hnot
  have hboundT : bound < T := lt_of_not_ge hnot
  let B := (bound + T) / 2
  have hB : 0 ≤ B := by
    dsimp [B]
    linarith
  have hBT : B < T := by
    dsimp [B]
    linarith
  have hpre : ∀ t ∈ Icc 0 B, min (p t).1 (p t).2 ≤ m₁ := by
    intro t ht
    by_contra hgt
    have hmem : t ∈ theorem103HittingSet p m₁ :=
      ⟨ht.1, le_of_not_ge hgt⟩
    have hTt : T ≤ t := by
      dsimp [T, theorem103FirstHittingTime]
      exact csInf_le hbelow hmem
    have htB : t ≤ B := ht.2
    linarith
  have hlen := hpreBound B hB hpre
  have hBbound : bound < B := by
    dsimp [B]
    linarith
  have : ¬ bound < B := not_lt_of_ge hlen
  exact this hBbound

/-- A nonempty hitting set for the actual global trajectory follows from
the pre-hitting estimate, provided the manuscript's lower invariant bound
has been established for all forward times. -/
theorem theorem103Trajectory_hitting_nonempty_of_invariant
    (S τ ρ η γ m₀ zbar m₁ eps r : ℝ) (p₀ : ℝ × ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 < eps)
    (hp₀ : p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1)
    (hinvariant : ∀ t, 0 ≤ t →
      m₀ ≤ min
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).1
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).2)
    (hr : 0 < r)
    (hrle : r ≤ simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) :
    (theorem103HittingSet
      (theorem103Trajectory S τ ρ η γ zbar eps p₀
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ) m₁).Nonempty := by
  let p := theorem103Trajectory S τ ρ η γ zbar eps p₀
    hS.le hτ hτ1 hρ hρ1 hη hη1 hγ
  let bound := simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r +
    Real.pi /
      (S * diagonalAminus ρ γ zbar r *
        Real.sqrt (RtauBminus τ ρ η γ zbar r * eps))
  apply theorem103HittingSet_nonempty_of_pre_hitting_bound p m₁ bound
  intro B hB hpre
  have hinvB : ∀ t ∈ Icc 0 B, m₀ ≤ min (p t).1 (p t).2 := by
    intro t ht
    exact hinvariant t ht.1
  exact theorem103Trajectory_pre_hitting_time_bound
    S τ ρ η γ m₀ zbar m₁ eps r p₀ B hτ hτ1 hρ hρ1 hη hη1
    hγ hγ1 hghost hS heps hp₀ hB hinvB hpre hr hrle

/-- Continuity plus nonemptiness makes the infimum hitting time attained.
The result is stated for arbitrary paths and requires continuity only on a
finite interval containing one hit. -/
theorem theorem103FirstHittingTime_attained_of_continuous
    (p : ℝ → ℝ × ℝ) (m₁ : ℝ)
    (hH : (theorem103HittingSet p m₁).Nonempty)
    (hcont : ∀ T, 0 ≤ T →
      ContinuousOn (fun t => min (p t).1 (p t).2) (Icc 0 T))
    (hstart : min (p 0).1 (p 0).2 < m₁) :
    0 ≤ theorem103FirstHittingTime p m₁ ∧
      min (p (theorem103FirstHittingTime p m₁)).1
        (p (theorem103FirstHittingTime p m₁)).2 = m₁ := by
  let q := fun t => min (p t).1 (p t).2
  have hHnonempty := hH
  obtain ⟨tHit, htHit⟩ := hH
  have hqcont := hcont tHit htHit.1
  let E := Icc (0 : ℝ) tHit ∩ {t | m₁ ≤ q t}
  have hEclosed : IsClosed E := by
    dsimp [E]
    exact hqcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hEnonempty : E.Nonempty :=
    ⟨tHit, ⟨⟨htHit.1, le_rfl⟩, htHit.2⟩⟩
  have hEbelow : BddBelow E :=
    ⟨0, by
      rintro t ⟨ht, _⟩
      exact ht.1⟩
  have hEleast := hEclosed.isLeast_csInf hEnonempty hEbelow
  have hEhit : sInf E ∈ theorem103HittingSet p m₁ :=
    ⟨hEleast.1.1.1, hEleast.1.2⟩
  have hHbelow : BddBelow (theorem103HittingSet p m₁) :=
    ⟨0, by
      rintro t ⟨ht, _⟩
      exact ht⟩
  have hT_eq : theorem103FirstHittingTime p m₁ = sInf E := by
    apply le_antisymm
    · exact csInf_le hHbelow hEhit
    · apply le_csInf hHnonempty
      intro t ht
      by_cases htle : t ≤ tHit
      · exact hEleast.2 ⟨⟨ht.1, htle⟩, ht.2⟩
      · have hEupper : sInf E ≤ tHit := hEleast.1.1.2
        exact le_trans hEupper (le_of_not_ge htle)
  have hTleHit : theorem103FirstHittingTime p m₁ ≤ tHit := by
    rw [hT_eq]
    exact hEleast.1.1.2
  have hTnonneg : 0 ≤ theorem103FirstHittingTime p m₁ := by
    rw [hT_eq]
    exact hEleast.1.1.1
  have hqT : m₁ ≤ q (theorem103FirstHittingTime p m₁) := by
    rw [hT_eq]
    exact hEleast.1.2
  have hqcontT := hcont (theorem103FirstHittingTime p m₁) hTnonneg
  have hnotStrict :
      ¬ m₁ < q (theorem103FirstHittingTime p m₁) := by
    intro hstrict
    have hvalue : m₁ ∈ Icc (q 0)
        (q (theorem103FirstHittingTime p m₁)) :=
      ⟨le_of_lt hstart, hqT⟩
    have himage := intermediate_value_Icc hTnonneg hqcontT hvalue
    rcases himage with ⟨s, hs, hqs⟩
    have hsH : s ∈ theorem103HittingSet p m₁ := by
      refine ⟨hs.1, ?_⟩
      change m₁ ≤ q s
      have hqs' : q s = m₁ := by simpa [q] using hqs
      rw [hqs']
    have hTles : theorem103FirstHittingTime p m₁ ≤ s :=
      csInf_le hHbelow hsH
    have hsT : s ≤ theorem103FirstHittingTime p m₁ := hs.2
    have hseq : s = theorem103FirstHittingTime p m₁ :=
      le_antisymm hsT hTles
    rw [hseq] at hqs
    have hqs' : q (theorem103FirstHittingTime p m₁) = m₁ := by
      simpa [q] using hqs
    rw [hqs'] at hstrict
    exact (lt_irrefl _ hstrict)
  have hqTeq : q (theorem103FirstHittingTime p m₁) = m₁ :=
    le_antisymm (le_of_not_gt hnotStrict) hqT
  simpa [q] using ⟨hTnonneg, hqTeq⟩

/-- The first-hitting endpoint and invariant state region for the actual
trajectory, conditional only on the forward invariant lower bound and
strictly sub-target initial state. -/
theorem theorem103Trajectory_firstHitting_attained_of_invariant
    (S τ ρ η γ m₀ zbar m₁ eps r : ℝ) (p₀ : ℝ × ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 < eps)
    (hp₀ : p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1)
    (hinitial : min p₀.1 p₀.2 < m₁)
    (hinvariant : ∀ t, 0 ≤ t →
      m₀ ≤ min
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).1
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).2)
    (hr : 0 < r)
    (hrle : r ≤ simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) :
    let T := theorem103PassageTime S τ ρ η γ m₁ zbar eps p₀
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ
    0 ≤ T ∧
      min
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ T).1
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ T).2 = m₁ ∧
      ∀ t ∈ Icc 0 T,
        m₀ ≤ min
          (theorem103Trajectory S τ ρ η γ zbar eps p₀
            hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).1
          (theorem103Trajectory S τ ρ η γ zbar eps p₀
            hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).2 := by
  let p := theorem103Trajectory S τ ρ η γ zbar eps p₀
    hS.le hτ hτ1 hρ hρ1 hη hη1 hγ
  let q := fun t => min (p t).1 (p t).2
  have hH := theorem103Trajectory_hitting_nonempty_of_invariant
    S τ ρ η γ m₀ zbar m₁ eps r p₀ hτ hτ1 hρ hρ1 hη hη1
    hγ hγ1 hghost hS heps hp₀ hinvariant hr hrle
  have hcont : ∀ T, 0 ≤ T → ContinuousOn q (Icc 0 T) := by
    intro T hT
    have hsolves := globalPlanarTrajectory_solvesOn_Icc S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) (probabilityLogit p₀)
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ T hT
    have hpcont : ContinuousOn p (Icc 0 T) := by
      intro t ht
      simpa [p, theorem103Trajectory] using
        (hsolves.2 t ht).continuousWithinAt
    intro t ht
    exact (hpcont t ht).fst.min (hpcont t ht).snd
  have hp0 : p 0 = p₀ := by
    dsimp [p]
    exact theorem103Trajectory_initial S τ ρ η γ zbar eps p₀
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ hp₀
  have hstartP : min (p 0).1 (p 0).2 < m₁ := by
    rw [hp0]
    exact hinitial
  have hstart : q 0 < m₁ := by
    simpa [q] using hstartP
  have hhit := theorem103FirstHittingTime_attained_of_continuous
    p m₁ hH hcont hstart
  change 0 ≤ theorem103FirstHittingTime p m₁ ∧
      q (theorem103FirstHittingTime p m₁) = m₁ ∧
      ∀ t ∈ Icc 0 (theorem103FirstHittingTime p m₁), m₀ ≤ q t
  refine ⟨hhit.1, hhit.2, ?_⟩
  intro t ht
  exact hinvariant t ht.1

/-- Initial states already above the target have hitting time zero. This
also records why endpoint equality to `m₁` cannot hold for every admissible
initial state in the manuscript's supremum. -/
theorem theorem103FirstHittingTime_eq_zero_of_initial
    (p : ℝ → ℝ × ℝ) (m₁ : ℝ)
    (hstart : m₁ ≤ min (p 0).1 (p 0).2) :
    theorem103FirstHittingTime p m₁ = 0 := by
  let H := theorem103HittingSet p m₁
  have hzero : (0 : ℝ) ∈ H := ⟨le_rfl, hstart⟩
  have hnonempty : H.Nonempty := ⟨0, hzero⟩
  have hbelow : BddBelow H := ⟨0, by
    rintro t ⟨ht, _⟩
    exact ht⟩
  apply le_antisymm
  · exact csInf_le hbelow hzero
  · apply le_csInf hnonempty
    intro t ht
    exact ht.1

#print axioms logitVectorField_contDiffAt
#print axioms logitVectorField_locally_lipschitz
#print axioms exists_logitODEOn_near
#print axioms logitODEOn_to_planarVectorField
#print axioms exists_planarVectorField_solution_near
#print axioms logitVectorField_bounded
#print axioms sigmoid_logOdds
#print axioms logitProbabilities_probabilityLogit
#print axioms logOdds_hasDerivAt
#print axioms exists_logitSolutionOn_Icc
#print axioms logitODEOn_Icc_unique
#print axioms existsUnique_logitSolutionOn_Icc
#print axioms globalLogitTrajectory_initial
#print axioms globalLogitTrajectory_hasDerivWithinAt
#print axioms globalLogitTrajectory_solvesOn_Icc
#print axioms globalLogitTrajectory_uniqueOn_Icc
#print axioms globalPlanarTrajectory_solvesOn_Icc
#print axioms globalPlanarTrajectory_hasDerivAt_of_pos
#print axioms planarSolution_logitCoordinates
#print axioms globalPlanarTrajectory_uniqueOn_Icc
#print axioms exists_globalPlanarTrajectory_for_initial
#print axioms theorem103Trajectory_hasDerivAt_of_pos
#print axioms theorem103PassageBound_pos
#print axioms theorem103Trajectory_pre_hitting_time_bound
#print axioms theorem103PassageTime_le_of_invariant
#print axioms theorem103Trajectory_hitting_nonempty_of_invariant
#print axioms theorem103FirstHittingTime_attained_of_continuous
#print axioms theorem103Trajectory_firstHitting_attained_of_invariant
#print axioms theorem103HittingSet_nonempty_of_pre_hitting_bound
#print axioms theorem103Trajectory_initial
#print axioms theorem103FirstHittingTime_eq_zero_of_initial

/-- On the first lower logit boundary, the actual logit vector field points
inward under the manuscript's simple-ghost hypotheses. -/
theorem logitVectorField_fst_nonneg_on_lower_boundary
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ) (θ : ℝ × ℝ)
    (hS : 0 ≤ S)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (heps : 0 ≤ eps)
    (hθ₁ : θ.1 = logOdds m₀)
    (hθ₂ : logOdds m₀ ≤ θ.2) :
    0 ≤ (logitVectorField S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) θ).1 := by
  have hm₀_lt_one : m₀ < 1 :=
    lt_trans hghost.m₀_lt_zbar
      (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)
  have hsig₀ : Real.sigmoid (logOdds m₀) = m₀ :=
    sigmoid_logOdds hghost.m₀_pos hm₀_lt_one
  have hprob₂ : m₀ ≤ Real.sigmoid θ.2 := by
    rw [← hsig₀]
    exact Real.sigmoid_strictMono.monotone hθ₂
  have hincentive := modelIncentive_weighted_min_nonneg
    τ ρ η γ m₀ zbar m₁ eps m₀ (Real.sigmoid θ.2)
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost heps
    le_rfl hghost.m₀_pos hprob₂ (Real.sigmoid_lt_one _).le
  have hincentive' : 0 ≤ modelIncentive τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) m₀ (Real.sigmoid θ.2) := by
    by_contra hneg
    exact (not_lt_of_ge hincentive)
      (mul_neg_of_pos_of_neg hghost.m₀_pos (lt_of_not_ge hneg))
  change 0 ≤ S * Real.sigmoid θ.1 * (1 - Real.sigmoid θ.1) *
    modelIncentive τ ρ η γ (Rtau τ ρ η γ zbar + eps)
      (Real.sigmoid θ.1) (Real.sigmoid θ.2)
  rw [hθ₁, hsig₀]
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg hS hghost.m₀_pos.le)
      (sub_nonneg.mpr hm₀_lt_one.le))
    hincentive'

/-- On the second lower logit boundary, the actual logit vector field points
inward under the manuscript's simple-ghost hypotheses. -/
theorem logitVectorField_snd_nonneg_on_lower_boundary
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ) (θ : ℝ × ℝ)
    (hS : 0 ≤ S)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (heps : 0 ≤ eps)
    (hθ₂ : θ.2 = logOdds m₀)
    (hθ₁ : logOdds m₀ ≤ θ.1) :
    0 ≤ (logitVectorField S τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) θ).2 := by
  have hm₀_lt_one : m₀ < 1 :=
    lt_trans hghost.m₀_lt_zbar
      (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)
  have hsig₀ : Real.sigmoid (logOdds m₀) = m₀ :=
    sigmoid_logOdds hghost.m₀_pos hm₀_lt_one
  have hprob₁ : m₀ ≤ Real.sigmoid θ.1 := by
    rw [← hsig₀]
    exact Real.sigmoid_strictMono.monotone hθ₁
  have hincentive := modelIncentive_weighted_min_nonneg
    τ ρ η γ m₀ zbar m₁ eps m₀ (Real.sigmoid θ.1)
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost heps
    le_rfl hghost.m₀_pos hprob₁ (Real.sigmoid_lt_one _).le
  have hincentive' : 0 ≤ modelIncentive τ ρ η γ
      (Rtau τ ρ η γ zbar + eps) m₀ (Real.sigmoid θ.1) := by
    by_contra hneg
    exact (not_lt_of_ge hincentive)
      (mul_neg_of_pos_of_neg hghost.m₀_pos (lt_of_not_ge hneg))
  change 0 ≤ S * Real.sigmoid θ.2 * (1 - Real.sigmoid θ.2) *
    modelIncentive τ ρ η γ (Rtau τ ρ η γ zbar + eps)
      (Real.sigmoid θ.2) (Real.sigmoid θ.1)
  rw [hθ₂, hsig₀]
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg hS hghost.m₀_pos.le)
      (sub_nonneg.mpr hm₀_lt_one.le))
    hincentive'

#print axioms logitVectorField_fst_nonneg_on_lower_boundary
#print axioms logitVectorField_snd_nonneg_on_lower_boundary

private noncomputable def lowerBarrier (c u : ℝ) : ℝ :=
  (max (c - u) 0) ^ 2 / 2

private theorem lowerBarrier_hasDerivAt (c x : ℝ) :
    HasDerivAt (lowerBarrier c) (-max (c - x) 0) x := by
  by_cases hlt : x < c
  · have hevent : ∀ᶠ y in 𝓝 x, y < c := Iio_mem_nhds hlt
    have heq : lowerBarrier c =ᶠ[𝓝 x] fun y : ℝ => (c - y) ^ 2 / 2 := by
      filter_upwards [hevent] with y hy
      simp [lowerBarrier, max_eq_left (le_of_lt (sub_pos.mpr hy))]
    have hlin : HasDerivAt (fun y : ℝ => c - y) (-1) x := by
      convert (hasDerivAt_const x c).sub (hasDerivAt_id x) using 1
      · rfl
      · norm_num
    have hpoly : HasDerivAt (fun y : ℝ => (c - y) ^ 2 / 2)
        (-(c - x)) x := by
      convert (hlin.pow 2).div_const 2 using 1
      simp
      ring
    have h := hpoly.congr_of_eventuallyEq heq
    simpa [lowerBarrier, max_eq_left (sub_nonneg.mpr hlt.le)] using h
  · by_cases hgt : c < x
    · have hevent : ∀ᶠ y in 𝓝 x, c < y := Ioi_mem_nhds hgt
      have heq : lowerBarrier c =ᶠ[𝓝 x] fun _ : ℝ => 0 := by
        filter_upwards [hevent] with y hy
        simp [lowerBarrier, max_eq_right (sub_nonpos.mpr hy.le)]
      have h := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
      simpa [lowerBarrier, max_eq_right (sub_nonpos.mpr hgt.le)] using h
    · have hxc : x = c := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      subst x
      rw [hasDerivAt_iff_tendsto_slope]
      have hbound : ∀ᶠ y in 𝓝[≠] c,
          |slope (lowerBarrier c) c y| ≤ |y - c| / 2 := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hyne : y ≠ c := by simpa using hy
        by_cases hylt : y < c
        · have hcypos : 0 < c - y := sub_pos.mpr hylt
          have hycneg : y - c < 0 := sub_neg.mpr hylt
          simp only [slope_def_field, lowerBarrier,
            max_eq_left (le_of_lt hcypos), sub_self, max_self]
          norm_num
          rw [abs_div]
          have hnum : 0 ≤ (c - y) ^ 2 / 2 :=
            div_nonneg (sq_nonneg _) (by norm_num)
          rw [abs_of_nonneg hnum, abs_of_neg hycneg]
          have hcancel : ((c - y) ^ 2 / 2) / (c - y) =
              (c - y) / 2 := by
            field_simp [ne_of_gt hcypos]
          have hneg : -(y - c) = c - y := by ring
          rw [hneg, hcancel]
        · have hygt : c < y :=
            lt_of_le_of_ne (le_of_not_gt hylt) (Ne.symm hyne)
          simp [slope_def_field, lowerBarrier,
            max_eq_right (sub_nonpos.mpr hygt.le)]
          positivity
      have hsmall (ε : ℝ) (hε : 0 < ε) :
          ∀ᶠ y in 𝓝[≠] c, |y - c| / 2 < ε := by
        have hc : ContinuousAt (fun y : ℝ => |y - c| / 2) c := by fun_prop
        have hev : ∀ᶠ y in 𝓝 c, |y - c| / 2 < ε :=
          hc.eventually (Iio_mem_nhds (by simpa using hε))
        exact hev.filter_mono nhdsWithin_le_nhds
      have htendsto : Tendsto (slope (lowerBarrier c) c)
          (𝓝[≠] c) (𝓝 0) := by
        apply tendsto_order.2
        constructor
        · intro a ha
          filter_upwards [hbound, hsmall (-a) (by linarith)] with y hyb hys
          have habs : |slope (lowerBarrier c) c y| < -a :=
            lt_of_le_of_lt hyb hys
          simpa using (abs_lt.mp habs).1
        · intro a ha
          filter_upwards [hbound, hsmall a ha] with y hyb hys
          have habs : |slope (lowerBarrier c) c y| < a :=
            lt_of_le_of_lt hyb hys
          exact (abs_lt.mp habs).2
      simpa using htendsto

set_option maxHeartbeats 0 in
theorem theorem103Trajectory_lower_invariant_on_Icc
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ) (p₀ : ℝ × ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 ≤ eps)
    (hp₀ : p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1)
    (hm₀₁ : m₀ ≤ p₀.1) (hm₀₂ : m₀ ≤ p₀.2)
    (T : ℝ) (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T,
      m₀ ≤ (theorem103Trajectory S τ ρ η γ zbar eps p₀
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).1 ∧
      m₀ ≤ (theorem103Trajectory S τ ρ η γ zbar eps p₀
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).2 := by
  let C := Rtau τ ρ η γ zbar + eps
  let θ₀ := probabilityLogit p₀
  let θ := globalLogitTrajectory S τ ρ η γ C θ₀
    hS.le hτ hτ1 hρ hρ1 hη hη1 hγ
  let c₀ := logOdds m₀
  have hm₀lt1 : m₀ < 1 :=
    lt_trans hghost.m₀_lt_zbar
      (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)
  have hlogit₁ : c₀ ≤ θ₀.1 := by
    change logOdds m₀ ≤ logOdds p₀.1
    apply (Real.sigmoid_strictMono.le_iff_le).1
    rw [sigmoid_logOdds hghost.m₀_pos hm₀lt1,
      sigmoid_logOdds hp₀.1.1 hp₀.1.2]
    exact hm₀₁
  have hlogit₂ : c₀ ≤ θ₀.2 := by
    change logOdds m₀ ≤ logOdds p₀.2
    apply (Real.sigmoid_strictMono.le_iff_le).1
    rw [sigmoid_logOdds hghost.m₀_pos hm₀lt1,
      sigmoid_logOdds hp₀.2.1 hp₀.2.2]
    exact hm₀₂
  have hsol := globalLogitTrajectory_solvesOn_Icc
    S τ ρ η γ C θ₀ hS.le hτ hτ1 hρ hρ1 hη hη1 hγ T hT
  have hθcont : ContinuousOn θ (Icc 0 T) := by
    intro t ht
    exact (hsol.2 t ht).continuousWithinAt
  have hθfstcont : ContinuousOn (fun t => (θ t).1) (Icc 0 T) :=
    hθcont.fst
  have hθsndcont : ContinuousOn (fun t => (θ t).2) (Icc 0 T) :=
    hθcont.snd
  obtain ⟨l₁, hl₁⟩ := isCompact_Icc.bddBelow_image hθfstcont
  obtain ⟨u₁, hu₁⟩ := isCompact_Icc.bddAbove_image hθfstcont
  obtain ⟨l₂, hl₂⟩ := isCompact_Icc.bddBelow_image hθsndcont
  obtain ⟨u₂, hu₂⟩ := isCompact_Icc.bddAbove_image hθsndcont
  let lo := min (min l₁ l₂) c₀
  let hi := max (max u₁ u₂) c₀
  let box : Set (ℝ × ℝ) := Icc lo hi ×ˢ Icc lo hi
  let project (z : ℝ × ℝ) : ℝ × ℝ :=
    (max z.1 c₀, max z.2 c₀)
  have hfield : ContDiff ℝ 2 (logitVectorField S τ ρ η γ C) :=
    logitVectorField_contDiff S τ ρ η γ C hρ hη
  have hfieldOn : ContDiffOn ℝ 2
      (logitVectorField S τ ρ η γ C) box := by
    exact (contDiffOn_univ.mpr hfield).mono (subset_univ _)
  obtain ⟨K, hK⟩ := hfieldOn.exists_lipschitzOnWith
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    (by simpa [box] using (convex_Icc lo hi).prod (convex_Icc lo hi))
    (by simpa [box] using isCompact_Icc.prod isCompact_Icc)
  let V : ℝ → ℝ := fun t =>
    lowerBarrier c₀ (θ t).1 + lowerBarrier c₀ (θ t).2
  let dV : ℝ → ℝ := fun t =>
    -max (c₀ - (θ t).1) 0 *
        (logitVectorField S τ ρ η γ C (θ t)).1 +
      -max (c₀ - (θ t).2) 0 *
        (logitVectorField S τ ρ η γ C (θ t)).2
  have hbarrierCont : Continuous (lowerBarrier c₀) := by
    fun_prop [lowerBarrier]
  have hVcont : ContinuousOn V (Icc 0 T) := by
    dsimp [V]
    exact (hbarrierCont.comp_continuousOn hθfstcont).add
      (hbarrierCont.comp_continuousOn hθsndcont)
  have hVinitial : V 0 = 0 := by
    have hθ₀actual : θ 0 = θ₀ := hsol.1
    have hfirst : c₀ ≤ (θ 0).1 := by simpa [hθ₀actual, θ₀, c₀] using hlogit₁
    have hsecond : c₀ ≤ (θ 0).2 := by simpa [hθ₀actual, θ₀, c₀] using hlogit₂
    simp [V, lowerBarrier, max_eq_right (sub_nonpos.mpr hfirst),
      max_eq_right (sub_nonpos.mpr hsecond)]
  have hVhas : ∀ t ∈ Ico 0 T, HasDerivWithinAt V (dV t) (Ici t) t := by
    intro t ht
    have hθt := globalLogitTrajectory_hasDerivWithinAt
      S τ ρ η γ C θ₀ hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t ht.1
    have hfirst := (lowerBarrier_hasDerivAt c₀ (θ t).1).comp_hasDerivWithinAt
      t hθt.fst
    have hsecond := (lowerBarrier_hasDerivAt c₀ (θ t).2).comp_hasDerivWithinAt
      t hθt.snd
    change HasDerivWithinAt
      (fun s => lowerBarrier c₀ (θ s).1 + lowerBarrier c₀ (θ s).2)
      (dV t) (Ici t) t
    convert hfirst.add hsecond using 1 <;> rfl
  have hVderivBound : ∀ t ∈ Ico 0 T, dV t ≤ 4 * (K : ℝ) * V t := by
    intro t ht
    let z := θ t
    let w := project z
    let q₁ := max (c₀ - z.1) 0
    let q₂ := max (c₀ - z.2) 0
    let f := logitVectorField S τ ρ η γ C z
    let g := logitVectorField S τ ρ η γ C w
    have hq₁ : 0 ≤ q₁ := le_max_right _ _
    have hq₂ : 0 ≤ q₂ := le_max_right _ _
    have hzbox : z ∈ box := by
      change z.1 ∈ Icc lo hi ∧ z.2 ∈ Icc lo hi
      constructor
      · constructor
        · dsimp [z, lo]
          exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (hl₁ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩))
        · dsimp [z, hi]
          exact le_trans (hu₁ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
            (le_trans (le_max_left _ _) (le_max_left _ _))
      · constructor
        · dsimp [z, lo]
          exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (hl₂ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩))
        · dsimp [z, hi]
          exact le_trans (hu₂ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
            (le_trans (le_max_right _ _) (le_max_left _ _))
    have hwbox : w ∈ box := by
      change w.1 ∈ Icc lo hi ∧ w.2 ∈ Icc lo hi
      constructor
      · constructor
        · dsimp [w, project, lo]
          exact le_trans (min_le_right _ _) (le_max_right _ _)
        · dsimp [w, project, hi]
          exact max_le
            (le_trans (hu₁ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
              (le_trans (le_max_left _ _) (le_max_left _ _)))
            (le_max_right _ _)
      · constructor
        · dsimp [w, project, lo]
          exact le_trans (min_le_right _ _) (le_max_right _ _)
        · dsimp [w, project, hi]
          exact max_le
            (le_trans (hu₂ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
              (le_trans (le_max_right _ _) (le_max_left _ _)))
            (le_max_right _ _)
    have hdiff₁ : z.1 - w.1 = -q₁ := by
      dsimp [w, project, q₁]
      by_cases hc : c₀ ≤ z.1
      · simp [max_eq_left hc, max_eq_right (sub_nonpos.mpr hc)]
      · have hx : z.1 < c₀ := lt_of_not_ge hc
        simp [max_eq_right hx.le, max_eq_left (sub_nonneg.mpr hx.le)]
    have hdiff₂ : z.2 - w.2 = -q₂ := by
      dsimp [w, project, q₂]
      by_cases hc : c₀ ≤ z.2
      · simp [max_eq_left hc, max_eq_right (sub_nonpos.mpr hc)]
      · have hx : z.2 < c₀ := lt_of_not_ge hc
        simp [max_eq_right hx.le, max_eq_left (sub_nonneg.mpr hx.le)]
    have hdistq : dist z w = max q₁ q₂ := by
      rw [dist_eq_norm, Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      rw [hdiff₁, hdiff₂]
      simp only [abs_neg, abs_of_nonneg hq₁, abs_of_nonneg hq₂]
    have hq₁le : q₁ ≤ dist z w := by rw [hdistq]; exact le_max_left _ _
    have hq₂le : q₂ ≤ dist z w := by rw [hdistq]; exact le_max_right _ _
    have hdistSq : dist z w ^ 2 ≤ q₁ ^ 2 + q₂ ^ 2 := by
      rw [hdistq]
      by_cases hqq : q₁ ≤ q₂
      · rw [max_eq_right hqq]
        nlinarith [sq_nonneg q₁]
      · rw [max_eq_left (le_of_not_ge hqq)]
        nlinarith [sq_nonneg q₂]
    have hdistF := hK.dist_le_mul z hzbox w hwbox
    have hF₁ : |f.1 - g.1| ≤ (K : ℝ) * dist z w := by
      have hcoord : |f.1 - g.1| ≤ dist f g := by
        calc
          |f.1 - g.1| = ‖f.1 - g.1‖ := by rw [Real.norm_eq_abs]
          _ ≤ max ‖f.1 - g.1‖ ‖f.2 - g.2‖ := le_max_left _ _
          _ = ‖f - g‖ := by
            rw [Prod.norm_def]
            simp
          _ = dist f g := (dist_eq_norm f g).symm
      exact hcoord.trans hdistF
    have hF₂ : |f.2 - g.2| ≤ (K : ℝ) * dist z w := by
      have hcoord : |f.2 - g.2| ≤ dist f g := by
        calc
          |f.2 - g.2| = ‖f.2 - g.2‖ := by rw [Real.norm_eq_abs]
          _ ≤ max ‖f.1 - g.1‖ ‖f.2 - g.2‖ := le_max_right _ _
          _ = ‖f - g‖ := by
            rw [Prod.norm_def]
            simp
          _ = dist f g := (dist_eq_norm f g).symm
      exact hcoord.trans hdistF
    have hterm₁ : -q₁ * f.1 ≤ q₁ * ((K : ℝ) * dist z w) := by
      by_cases hqpos : 0 < q₁
      · have hxlt : z.1 < c₀ := by
          by_contra hn
          have hc : c₀ - z.1 ≤ 0 := sub_nonpos.mpr (le_of_not_gt hn)
          have : q₁ = 0 := by
            dsimp [q₁]
            rw [max_eq_right hc]
          linarith
        have hboundary : 0 ≤ g.1 := by
          have h := logitVectorField_fst_nonneg_on_lower_boundary
            S τ ρ η γ m₀ zbar m₁ eps w hS.le hτ hτ1 hρ hρ1.le
            hη hη1 hγ hγ1 hghost heps
            (by
              dsimp [w, project, c₀]
              exact max_eq_right hxlt.le)
            (by
              dsimp [w, project, c₀]
              exact le_max_right _ _)
          simpa [g] using h
        have hfirst : -q₁ * g.1 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq₁) hboundary
        have hsecond : -q₁ * (f.1 - g.1) ≤ q₁ * |f.1 - g.1| := by
          calc
            -q₁ * (f.1 - g.1) = q₁ * (-(f.1 - g.1)) := by ring
            _ ≤ q₁ * |f.1 - g.1| :=
              mul_le_mul_of_nonneg_left (neg_le_abs _) hq₁
        calc
          -q₁ * f.1 = -q₁ * g.1 + -q₁ * (f.1 - g.1) := by ring
          _ ≤ 0 + q₁ * |f.1 - g.1| := add_le_add hfirst hsecond
          _ ≤ q₁ * ((K : ℝ) * dist z w) :=
            by simpa only [zero_add] using
              mul_le_mul_of_nonneg_left hF₁ hq₁
      · have hqzero : q₁ = 0 := le_antisymm (le_of_not_gt hqpos) hq₁
        simp [hqzero]
    have hterm₂ : -q₂ * f.2 ≤ q₂ * ((K : ℝ) * dist z w) := by
      by_cases hqpos : 0 < q₂
      · have hylt : z.2 < c₀ := by
          by_contra hn
          have hc : c₀ - z.2 ≤ 0 := sub_nonpos.mpr (le_of_not_gt hn)
          have : q₂ = 0 := by
            dsimp [q₂]
            rw [max_eq_right hc]
          linarith
        have hboundary : 0 ≤ g.2 := by
          have h := logitVectorField_snd_nonneg_on_lower_boundary
            S τ ρ η γ m₀ zbar m₁ eps w hS.le hτ hτ1 hρ hρ1.le
            hη hη1 hγ hγ1 hghost heps
            (by
              dsimp [w, project, c₀]
              exact max_eq_right hylt.le)
            (by
              dsimp [w, project, c₀]
              exact le_max_right _ _)
          simpa [g] using h
        have hfirst : -q₂ * g.2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq₂) hboundary
        have hsecond : -q₂ * (f.2 - g.2) ≤ q₂ * |f.2 - g.2| := by
          calc
            -q₂ * (f.2 - g.2) = q₂ * (-(f.2 - g.2)) := by ring
            _ ≤ q₂ * |f.2 - g.2| :=
              mul_le_mul_of_nonneg_left (neg_le_abs _) hq₂
        calc
          -q₂ * f.2 = -q₂ * g.2 + -q₂ * (f.2 - g.2) := by ring
          _ ≤ 0 + q₂ * |f.2 - g.2| := add_le_add hfirst hsecond
          _ ≤ q₂ * ((K : ℝ) * dist z w) :=
            by simpa only [zero_add] using
              mul_le_mul_of_nonneg_left hF₂ hq₂
      · have hqzero : q₂ = 0 := le_antisymm (le_of_not_gt hqpos) hq₂
        simp [hqzero]
    have hqsum : q₁ + q₂ ≤ 2 * dist z w := by
      linarith
    have hVformula : V t = (q₁ ^ 2 + q₂ ^ 2) / 2 := by
      simp [V, lowerBarrier, z, q₁, q₂]
      ring
    calc
      dV t = -q₁ * f.1 + -q₂ * f.2 := by
        simp [dV, z, q₁, q₂, f]
      _ ≤ q₁ * ((K : ℝ) * dist z w) +
          q₂ * ((K : ℝ) * dist z w) := add_le_add hterm₁ hterm₂
      _ = (q₁ + q₂) * ((K : ℝ) * dist z w) := by ring
      _ ≤ (2 * dist z w) * ((K : ℝ) * dist z w) :=
        mul_le_mul_of_nonneg_right hqsum (by positivity)
      _ = 2 * (K : ℝ) * dist z w ^ 2 := by ring
      _ ≤ 2 * (K : ℝ) * (q₁ ^ 2 + q₂ ^ 2) := by
        exact mul_le_mul_of_nonneg_left hdistSq
          (by positivity : 0 ≤ 2 * (K : ℝ))
      _ = 4 * (K : ℝ) * V t := by rw [hVformula]; ring
  have hVliminf : ∀ t ∈ Ico 0 T, ∀ r, dV t < r →
      ∃ᶠ s in 𝓝[>] t, (s - t)⁻¹ * (V s - V t) < r := by
    intro t ht r hr
    exact (hVhas t ht).liminf_right_slope_le hr
  have hVbound := le_gronwallBound_of_liminf_deriv_right_le
    (δ := 0) (K := 4 * (K : ℝ)) (ε := 0)
    hVcont hVliminf hVinitial.le
    (fun t ht => by simpa using hVderivBound t ht)
  have hVzero : ∀ t ∈ Icc 0 T, V t = 0 := by
    intro t ht
    have hle : V t ≤ 0 := by
      calc
        V t ≤ gronwallBound 0 (4 * (K : ℝ)) 0 (t - 0) :=
          hVbound t ht
        _ = 0 := gronwallBound_ε0_δ0 _ _
    have hnonneg : 0 ≤ V t := by
      dsimp [V, lowerBarrier]
      positivity
    linarith
  intro t ht
  have hθt := hVzero t ht
  have hbar₁nonneg : 0 ≤ lowerBarrier c₀ (θ t).1 := by
    dsimp [lowerBarrier]
    positivity
  have hbar₂nonneg : 0 ≤ lowerBarrier c₀ (θ t).2 := by
    dsimp [lowerBarrier]
    positivity
  have hbar₁zero : lowerBarrier c₀ (θ t).1 = 0 := by
    dsimp [V] at hθt
    nlinarith
  have hbar₂zero : lowerBarrier c₀ (θ t).2 = 0 := by
    dsimp [V] at hθt
    nlinarith
  have hmax₁zero : max (c₀ - (θ t).1) 0 = 0 := by
    have hsq : (max (c₀ - (θ t).1) 0) ^ 2 = 0 := by
      dsimp [lowerBarrier] at hbar₁zero
      linarith
    nlinarith [sq_nonneg (max (c₀ - (θ t).1) 0)]
  have hmax₂zero : max (c₀ - (θ t).2) 0 = 0 := by
    have hsq : (max (c₀ - (θ t).2) 0) ^ 2 = 0 := by
      dsimp [lowerBarrier] at hbar₂zero
      linarith
    nlinarith [sq_nonneg (max (c₀ - (θ t).2) 0)]
  have hθlower₁ : c₀ ≤ (θ t).1 := by
    have hle : c₀ - (θ t).1 ≤ 0 :=
      (max_eq_right_iff.mp hmax₁zero)
    linarith
  have hθlower₂ : c₀ ≤ (θ t).2 := by
    have hle : c₀ - (θ t).2 ≤ 0 :=
      (max_eq_right_iff.mp hmax₂zero)
    linarith
  have hp₁ : m₀ ≤ Real.sigmoid (θ t).1 := by
    have h := Real.sigmoid_strictMono.monotone hθlower₁
    simpa [c₀, sigmoid_logOdds hghost.m₀_pos hm₀lt1] using h
  have hp₂ : m₀ ≤ Real.sigmoid (θ t).2 := by
    have h := Real.sigmoid_strictMono.monotone hθlower₂
    simpa [c₀, sigmoid_logOdds hghost.m₀_pos hm₀lt1] using h
  have hprob : theorem103Trajectory S τ ρ η γ zbar eps p₀
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t =
      (Real.sigmoid (θ t).1, Real.sigmoid (θ t).2) := by
    rfl
  rw [hprob]
  exact ⟨hp₁, hp₂⟩

theorem theorem103Trajectory_lower_invariant
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ) (p₀ : ℝ × ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 ≤ eps)
    (hp₀ : p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1)
    (hm₀₁ : m₀ ≤ p₀.1) (hm₀₂ : m₀ ≤ p₀.2)
    (t : ℝ) (ht : 0 ≤ t) :
    m₀ ≤ (theorem103Trajectory S τ ρ η γ zbar eps p₀
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).1 ∧
    m₀ ≤ (theorem103Trajectory S τ ρ η γ zbar eps p₀
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).2 := by
  have h := theorem103Trajectory_lower_invariant_on_Icc
    S τ ρ η γ m₀ zbar m₁ eps p₀ hτ hτ1 hρ hρ1 hη hη1 hγ hγ1
    hghost hS heps hp₀ hm₀₁ hm₀₂ t ht t ⟨ht, le_rfl⟩
  exact h

theorem theorem103Trajectory_passage_time_le
    (S τ ρ η γ m₀ zbar m₁ eps r : ℝ) (p₀ : ℝ × ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 < eps)
    (hp₀ : p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1)
    (hm₀₁ : m₀ ≤ p₀.1) (hm₀₂ : m₀ ≤ p₀.2)
    (hr : 0 < r)
    (hrle : r ≤ simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) :
    theorem103PassageTime S τ ρ η γ m₁ zbar eps p₀
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ ≤
      simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r +
        Real.pi /
          (S * diagonalAminus ρ γ zbar r *
            Real.sqrt (RtauBminus τ ρ η γ zbar r * eps)) := by
  apply theorem103PassageTime_le_of_invariant
    S τ ρ η γ m₀ zbar m₁ eps r p₀ hτ hτ1 hρ hρ1 hη hη1
    hγ hγ1 hghost hS heps hp₀
  · intro t ht
    have h := theorem103Trajectory_lower_invariant
      S τ ρ η γ m₀ zbar m₁ eps p₀ hτ hτ1 hρ hρ1 hη hη1
      hγ hγ1 hghost hS heps.le hp₀ hm₀₁ hm₀₂ t ht
    exact le_min h.1 h.2
  · exact hr
  · exact hrle

theorem theorem103Trajectory_firstHitting_attained_of_lower_bounds
    (S τ ρ η γ m₀ zbar m₁ eps r : ℝ) (p₀ : ℝ × ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 < eps)
    (hp₀ : p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1)
    (hm₀₁ : m₀ ≤ p₀.1) (hm₀₂ : m₀ ≤ p₀.2)
    (hinitial : min p₀.1 p₀.2 < m₁)
    (hr : 0 < r)
    (hrle : r ≤ simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) :
    let T := theorem103PassageTime S τ ρ η γ m₁ zbar eps p₀
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ
    0 ≤ T ∧
      min (theorem103Trajectory S τ ρ η γ zbar eps p₀
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ T).1
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ T).2 = m₁ ∧
      ∀ t ∈ Icc 0 T,
        m₀ ≤ min (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).1
          (theorem103Trajectory S τ ρ η γ zbar eps p₀
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).2 := by
  let hinvariant : ∀ t, 0 ≤ t →
      m₀ ≤ min (theorem103Trajectory S τ ρ η γ zbar eps p₀
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).1
        (theorem103Trajectory S τ ρ η γ zbar eps p₀
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t).2 := by
    intro t ht
    have h := theorem103Trajectory_lower_invariant
      S τ ρ η γ m₀ zbar m₁ eps p₀ hτ hτ1 hρ hρ1 hη hη1
      hγ hγ1 hghost hS heps.le hp₀ hm₀₁ hm₀₂ t ht
    exact le_min h.1 h.2
  simpa [theorem103PassageTime] using
    (theorem103Trajectory_firstHitting_attained_of_invariant
      S τ ρ η γ m₀ zbar m₁ eps r p₀ hτ hτ1 hρ hρ1 hη hη1
      hγ hγ1 hghost hS heps hp₀ hinitial hinvariant hr hrle)

theorem theorem103Trajectory_passage_time_eq_zero_of_initial
    (S τ ρ η γ zbar m₁ eps : ℝ) (p₀ : ℝ × ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hS : 0 ≤ S)
    (hp₀ : p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1)
    (hstart : m₁ ≤ min p₀.1 p₀.2) :
    theorem103PassageTime S τ ρ η γ m₁ zbar eps p₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ = 0 := by
  let p := theorem103Trajectory S τ ρ η γ zbar eps p₀
    hS hτ hτ1 hρ hρ1 hη hη1 hγ
  have hp0 : p 0 = p₀ := theorem103Trajectory_initial
    S τ ρ η γ zbar eps p₀ hS hτ hτ1 hρ hρ1 hη hη1 hγ hp₀
  have hstart' : m₁ ≤ min (p 0).1 (p 0).2 := by
    rw [hp0]
    exact hstart
  simpa [theorem103PassageTime, p] using
    (theorem103FirstHittingTime_eq_zero_of_initial p m₁ hstart')

theorem theorem103Trajectory_uniform_passage_time_sup_le
    (S τ ρ η γ m₀ zbar m₁ eps r : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 < eps)
    (hr : 0 < r)
    (hrle : r ≤ simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) :
    let passageTimes := (fun p₀ : ℝ × ℝ =>
      theorem103PassageTime S τ ρ η γ m₁ zbar eps p₀
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ) ''
      {p₀ | p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1 ∧
        m₀ ≤ p₀.1 ∧ m₀ ≤ p₀.2}
    sSup passageTimes ≤
      simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r +
        Real.pi /
          (S * diagonalAminus ρ γ zbar r *
            Real.sqrt (RtauBminus τ ρ η γ zbar r * eps)) := by
  dsimp only
  have hm₀lt1 : m₀ < 1 :=
    lt_trans hghost.m₀_lt_zbar
      (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)
  have hmember :
      ((m₀, m₀) : ℝ × ℝ).1 ∈ Ioo 0 1 ∧
        ((m₀, m₀) : ℝ × ℝ).2 ∈ Ioo 0 1 ∧
        m₀ ≤ ((m₀, m₀) : ℝ × ℝ).1 ∧
        m₀ ≤ ((m₀, m₀) : ℝ × ℝ).2 := by
    exact ⟨⟨hghost.m₀_pos, hm₀lt1⟩, ⟨hghost.m₀_pos, hm₀lt1⟩,
      le_rfl, le_rfl⟩
  have hnonempty : ((fun p₀ : ℝ × ℝ =>
      theorem103PassageTime S τ ρ η γ m₁ zbar eps p₀
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ) ''
      {p₀ | p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1 ∧
        m₀ ≤ p₀.1 ∧ m₀ ≤ p₀.2}).Nonempty := by
    exact ⟨theorem103PassageTime S τ ρ η γ m₁ zbar eps (m₀, m₀)
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ,
      ⟨(m₀, m₀), hmember, rfl⟩⟩
  apply csSup_le hnonempty
  intro y hy
  rcases hy with ⟨p₀, hp₀, rfl⟩
  exact theorem103Trajectory_passage_time_le
    S τ ρ η γ m₀ zbar m₁ eps r p₀ hτ hτ1 hρ hρ1 hη hη1
    hγ hγ1 hghost hS heps ⟨hp₀.1, hp₀.2.1⟩ hp₀.2.2.1 hp₀.2.2.2
    hr hrle

theorem planarVectorField_swap
    (S τ ρ η γ C x y : ℝ) :
    planarVectorField S τ ρ η γ C y x =
      Prod.swap (planarVectorField S τ ρ η γ C x y) := by
  rfl

theorem globalPlanarTrajectory_diagonalOn_Icc
    (S τ ρ η γ C a : ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (ha : a ∈ Ioo 0 1) (T : ℝ) (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T,
      (globalPlanarTrajectory S τ ρ η γ C
        (probabilityLogit (a, a)) hS hτ hτ1 hρ hρ1 hη hη1 hγ t).1 =
      (globalPlanarTrajectory S τ ρ η γ C
        (probabilityLogit (a, a)) hS hτ hτ1 hρ hρ1 hη hη1 hγ t).2 := by
  let p := globalPlanarTrajectory S τ ρ η γ C
    (probabilityLogit (a, a)) hS hτ hτ1 hρ hρ1 hη hη1 hγ
  have hp₀ : (a, a).1 ∈ Ioo 0 1 ∧ (a, a).2 ∈ Ioo 0 1 := ⟨ha, ha⟩
  have hpstart : p 0 = (a, a) := by
    dsimp [p]
    rw [globalPlanarTrajectory_initial]
    exact logitProbabilities_probabilityLogit (a, a) hp₀
  have hsolves := globalPlanarTrajectory_solvesOn_Icc
    S τ ρ η γ C (probabilityLogit (a, a))
    hS hτ hτ1 hρ hρ1 hη hη1 hγ T hT
  have hopen : ∀ t ∈ Icc 0 T,
      (p t).1 ∈ Ioo 0 1 ∧ (p t).2 ∈ Ioo 0 1 := by
    intro t ht
    exact globalPlanarTrajectory_mem_openSquare S τ ρ η γ C
      (probabilityLogit (a, a)) hS hτ hτ1 hρ hρ1 hη hη1 hγ t
  have hswapstart : (fun t => Prod.swap (p t)) 0 = (a, a) := by
    change ((p 0).2, (p 0).1) = (a, a)
    rw [hpstart]
  have hswapopen : ∀ t ∈ Icc 0 T,
      (Prod.swap (p t)).1 ∈ Ioo 0 1 ∧
      (Prod.swap (p t)).2 ∈ Ioo 0 1 := by
    intro t ht
    rcases hopen t ht with ⟨hfst, hsnd⟩
    exact ⟨hsnd, hfst⟩
  have hswapode : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s => Prod.swap (p s))
        (planarVectorField S τ ρ η γ C
          (Prod.swap (p t)).1 (Prod.swap (p t)).2)
        (Icc 0 T) t := by
    intro t ht
    have h := hsolves.2 t ht
    rw [planarVectorField_swap]
    change HasDerivWithinAt (fun s => ((p s).2, (p s).1))
      (Prod.swap (planarVectorField S τ ρ η γ C (p t).1 (p t).2))
      (Icc 0 T) t
    exact h.snd.prodMk h.fst
  have hunique := globalPlanarTrajectory_uniqueOn_Icc
    S τ ρ η γ C (a, a) hS hτ hτ1 hρ hρ1 hη hη1 hγ hp₀
    T hT (fun t => Prod.swap (p t)) hswapstart hswapopen hswapode
  intro t ht
  have heq := hunique ht
  have hfst := congrArg Prod.fst heq
  simpa [p, Prod.swap] using hfst

theorem theorem103Trajectory_diagonal_passage_time_eq
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 < eps) :
    theorem103PassageTime S τ ρ η γ m₁ zbar eps (m₀, m₀)
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ =
    diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps := by
  let r := simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  have hr := (simpleGhostPassageRadius_spec τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost).1
  have hp₀ : (m₀, m₀).1 ∈ Ioo 0 1 ∧ (m₀, m₀).2 ∈ Ioo 0 1 := by
    exact ⟨⟨hghost.m₀_pos,
      lt_trans hghost.m₀_lt_zbar
        (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)⟩,
      ⟨hghost.m₀_pos,
        lt_trans hghost.m₀_lt_zbar
          (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)⟩⟩
  have hinitial : min (m₀ : ℝ) m₀ < m₁ := by
    simpa [min_self] using hghost.m₀_lt_zbar.trans hghost.zbar_lt_m₁
  let p := theorem103Trajectory S τ ρ η γ zbar eps (m₀, m₀)
    hS.le hτ hτ1 hρ hρ1 hη hη1 hγ
  let T := theorem103PassageTime S τ ρ η γ m₁ zbar eps (m₀, m₀)
    hS.le hτ hτ1 hρ hρ1 hη hη1 hγ
  have hatt := theorem103Trajectory_firstHitting_attained_of_lower_bounds
    S τ ρ η γ m₀ zbar m₁ eps r (m₀, m₀)
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost hS heps hp₀
    le_rfl le_rfl hinitial hr le_rfl
  have hTnonneg : 0 ≤ T := hatt.1
  have hendpoint : min (p T).1 (p T).2 = m₁ := hatt.2.1
  have hinvariant : ∀ t ∈ Icc 0 T,
      m₀ ≤ min (p t).1 (p t).2 := hatt.2.2
  have hdiag : ∀ t ∈ Icc 0 T, (p t).1 = (p t).2 := by
    intro t ht
    simpa [p, theorem103Trajectory] using
      globalPlanarTrajectory_diagonalOn_Icc
        S τ ρ η γ (Rtau τ ρ η γ zbar + eps) m₀
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ hp₀.1 T hTnonneg t ht
  let q := fun t => (p t).1
  have hqstart : q 0 = m₀ := by
    have h := theorem103Trajectory_initial S τ ρ η γ zbar eps
      (m₀, m₀) hS.le hτ hτ1 hρ hρ1 hη hη1 hγ hp₀
    simp [q, p, h]
  have hqT : q T = m₁ := by
    have hdiagT := hdiag T ⟨hTnonneg, le_rfl⟩
    simpa [q, hdiagT] using hendpoint
  have hbelow : BddBelow (theorem103HittingSet p m₁) :=
    ⟨0, by
      rintro t ⟨ht, _⟩
      exact ht⟩
  have hqrange : ∀ t ∈ Icc 0 T, q t ∈ Icc m₀ m₁ := by
    intro t ht
    have hmin := hinvariant t ht
    have hdiag_t := hdiag t ht
    have hlo : m₀ ≤ q t := by
      simpa [q, hdiag_t] using hmin
    have hhi : q t ≤ m₁ := by
      by_contra hn
      have hgt : m₁ < q t := lt_of_not_ge hn
      have hmem : t ∈ theorem103HittingSet p m₁ := by
        change 0 ≤ t ∧ m₁ ≤ min (p t).1 (p t).2
        have hminEq : min (p t).1 (p t).2 = q t := by
          simp [q, hdiag_t]
        exact ⟨ht.1, by rw [hminEq]; exact hgt.le⟩
      have hTle : T ≤ t := by
        change sInf (theorem103HittingSet p m₁) ≤ t
        exact csInf_le hbelow hmem
      have hteq : t = T := le_antisymm ht.2 hTle
      rw [hteq] at hgt
      rw [hqT] at hgt
      exact (lt_irrefl m₁) hgt
    exact ⟨hlo, hhi⟩
  have hsolves := globalPlanarTrajectory_solvesOn_Icc
    S τ ρ η γ (Rtau τ ρ η γ zbar + eps) (probabilityLogit (m₀, m₀))
    hS.le hτ hτ1 hρ hρ1 hη hη1 hγ T hTnonneg
  have hqcont : ContinuousOn q (Icc 0 T) := by
    intro t ht
    exact (hsolves.2 t ht).continuousWithinAt.fst
  have hqderiv : ∀ t ∈ Ioo 0 T,
      HasDerivAt q
        (diagonalScalarField S τ ρ η γ zbar eps (q t)) t := by
    intro t ht
    have hpderiv := globalPlanarTrajectory_hasDerivAt_of_pos
      S τ ρ η γ (Rtau τ ρ η γ zbar + eps) (probabilityLogit (m₀, m₀))
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t ht.1
    have hfirst : HasDerivAt (fun s => (p s).1)
        (planarVectorField S τ ρ η γ
          (Rtau τ ρ η γ zbar + eps) (p t).1 (p t).2).1 t := by
      have hproj := (hasFDerivAt_fst.comp t hpderiv.hasFDerivAt).hasDerivAt
      simpa [Function.comp_def, p, theorem103Trajectory] using hproj
    have htIcc : t ∈ Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hcoords := hdiag t htIcc
    have hopen := globalPlanarTrajectory_mem_openSquare
      S τ ρ η γ (Rtau τ ρ η γ zbar + eps) (probabilityLogit (m₀, m₀))
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ t
    have hfield :
        (planarVectorField S τ ρ η γ
          (Rtau τ ρ η γ zbar + eps) (p t).1 (p t).2).1 =
        diagonalScalarField S τ ρ η γ zbar eps (q t) := by
      rw [← hcoords, planarVectorField_fst]
      dsimp [q]
      rw [diagonalScalarField_eq_model_ode S τ ρ η γ zbar eps
        (p t).1 hρ hopen.1.1]
    simpa [q] using hfirst.congr_deriv hfield
  let F := diagonalFlightTime S τ ρ η γ m₀ zbar m₁ eps
  let g := fun t : ℝ => F (q t) - t
  have hFcont : ContinuousOn F (Icc m₀ m₁) :=
    diagonalFlightTime_continuousOn S τ ρ η γ m₀ zbar m₁ eps
      hS hρ hη hγ heps hghost
  have hFcomp : ContinuousOn (fun t => F (q t)) (Icc 0 T) :=
    hFcont.comp hqcont hqrange
  have hgcont : ContinuousOn g (Icc 0 T) := by
    dsimp [g]
    exact hFcomp.sub continuousOn_id
  have hFstart : F m₀ = 0 :=
    diagonalFlightTime_at_start S τ ρ η γ m₀ zbar m₁ eps
  have hgstart : g 0 = 0 := by
    simp [g, hqstart, hFstart]
  have hTpos : 0 < T := by
    by_contra hn
    have hTzero : T = 0 := le_antisymm (le_of_not_gt hn) hTnonneg
    have hminzero : min (p 0).1 (p 0).2 = m₁ := by
      simpa [hTzero] using hendpoint
    have hdiagzero := hdiag 0 ⟨le_rfl, hTnonneg⟩
    have hzero' : (p 0).2 = m₁ := by
      simpa [hdiagzero] using hminzero
    have hzero : (p 0).1 = m₁ := hdiagzero.trans hzero'
    have hstart : (p 0).1 = m₀ := by simpa [q] using hqstart
    have hm₀m₁ : m₀ < m₁ := by simpa [min_self] using hinitial
    linarith
  have hgdifferentiable : DifferentiableOn ℝ g (Ioo 0 T) := by
    intro s hs
    have hsIcc : s ∈ Icc 0 T := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hstate := hqrange s hsIcc
    have hFder := diagonalFlightTime_hasDerivAt
      S τ ρ η γ m₀ zbar m₁ eps (q s)
      hS hρ hη hγ heps hghost hstate
    have hqder := hqderiv s hs
    have hfieldpos := diagonalScalarField_pos_on_simpleGhost_interval
      S τ ρ η γ m₀ zbar m₁ eps (q s)
      hS hρ hγ heps hghost hstate.1 hstate.2
    have hkernel :
        diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps (q s) =
          (diagonalScalarField S τ ρ η γ zbar eps (q s))⁻¹ := by
      dsimp [diagonalFlightKernel]
      rw [diagonalStateClamp_eq_self m₀ m₁ (q s) hstate.1 hstate.2]
    have hcomp : HasDerivAt (fun u : ℝ => F (q u))
        (diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps (q s) *
          diagonalScalarField S τ ρ η γ zbar eps (q s)) s :=
      hFder.comp s hqder
    have hprod :
        diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps (q s) *
          diagonalScalarField S τ ρ η γ zbar eps (q s) = 1 := by
      rw [hkernel]
      exact inv_mul_cancel₀ hfieldpos.ne'
    have hcomp' : HasDerivAt (fun u : ℝ => F (q u)) 1 s := by
      convert hcomp using 1
      exact hprod.symm
    have hgder : HasDerivAt g 0 s := by
      change HasDerivAt ((fun u : ℝ => F (q u)) - id) 0 s
      simpa using hcomp'.sub (hasDerivAt_id s)
    exact hgder.differentiableAt.differentiableWithinAt
  have hderivZero : ∀ s ∈ Ioo 0 T, deriv g s = 0 := by
    intro s hs
    have hsIcc : s ∈ Icc 0 T := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hstate := hqrange s hsIcc
    have hFder := diagonalFlightTime_hasDerivAt
      S τ ρ η γ m₀ zbar m₁ eps (q s)
      hS hρ hη hγ heps hghost hstate
    have hqder := hqderiv s hs
    have hfieldpos := diagonalScalarField_pos_on_simpleGhost_interval
      S τ ρ η γ m₀ zbar m₁ eps (q s)
      hS hρ hγ heps hghost hstate.1 hstate.2
    have hkernel :
        diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps (q s) =
          (diagonalScalarField S τ ρ η γ zbar eps (q s))⁻¹ := by
      dsimp [diagonalFlightKernel]
      rw [diagonalStateClamp_eq_self m₀ m₁ (q s) hstate.1 hstate.2]
    have hcomp : HasDerivAt (fun u : ℝ => F (q u))
        (diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps (q s) *
          diagonalScalarField S τ ρ η γ zbar eps (q s)) s :=
      hFder.comp s hqder
    have hprod :
        diagonalFlightKernel S τ ρ η γ m₀ zbar m₁ eps (q s) *
          diagonalScalarField S τ ρ η γ zbar eps (q s) = 1 := by
      rw [hkernel]
      exact inv_mul_cancel₀ hfieldpos.ne'
    have hcomp' : HasDerivAt (fun u : ℝ => F (q u)) 1 s := by
      convert hcomp using 1
      exact hprod.symm
    have hgder : HasDerivAt g 0 s := by
      change HasDerivAt ((fun u : ℝ => F (q u)) - id) 0 s
      simpa using hcomp'.sub (hasDerivAt_id s)
    exact hgder.deriv
  obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope g hTpos hgcont hgdifferentiable
  rw [hderivZero s hs] at hslope
  have hquot : (g T - g 0) / (T - 0) = 0 := by linarith
  have hnum : g T - g 0 = 0 := by
    have hden : T - 0 ≠ 0 := by linarith
    field_simp [hden] at hquot
    linarith
  have hFgT : F (q T) = T := by
    have hgeq : g T = g 0 := sub_eq_zero.mp hnum
    rw [hgstart] at hgeq
    dsimp [g] at hgeq
    linarith
  have hduration : diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps = T := by
    calc
      diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps = F m₁ := rfl
      _ = F (q T) := by rw [hqT]
      _ = T := hFgT
  exact hduration.symm

private theorem diagonalWeightInf_tendsto (zbar : ℝ) :
    Tendsto
      (fun r : ℝ => sInf ((fun u : ℝ => u * (1 - u) ^ 2) ''
        Icc (zbar - 2 * r) (zbar + r)))
      (𝓝[>] (0 : ℝ)) (𝓝 (zbar * (1 - zbar) ^ 2)) := by
  let f : ℝ → ℝ := fun u => u * (1 - u) ^ 2
  let a := f zbar
  have hcontinuous : ContinuousAt f zbar := by
    dsimp [f]
    fun_prop
  have hnear : ∀ ε > 0, ∃ δ > 0, ∀ r, 0 < r → r < δ →
      |sInf (f '' Icc (zbar - 2 * r) (zbar + r)) - a| < ε := by
    intro ε hε
    have hclose : ∀ᶠ u in 𝓝 zbar, dist (f u) (f zbar) < ε / 2 :=
      hcontinuous.tendsto.eventually
        (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))
    obtain ⟨δc, hδc, hball⟩ := Metric.eventually_nhds_iff.mp hclose
    let δ := δc / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    refine ⟨δ, hδ, ?_⟩
    intro r hr hrδ
    have htwor : 2 * r < δc := by dsimp [δ] at hrδ; nlinarith
    have hwindow : ∀ u ∈ Icc (zbar - 2 * r) (zbar + r),
        a - ε / 2 < f u ∧ f u < a + ε / 2 := by
      intro u hu
      have huabs : |u - zbar| ≤ 2 * r := by
        rw [abs_le]
        constructor <;> nlinarith [hu.1, hu.2]
      have huBall : dist u zbar < δc := by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt huabs htwor
      have hdist := hball (Metric.mem_ball.mpr huBall)
      rw [Real.dist_eq] at hdist
      have hbounds := abs_lt.mp hdist
      dsimp [a] at hbounds ⊢
      constructor <;> linarith
    let values := f '' Icc (zbar - 2 * r) (zbar + r)
    have hnonempty : values.Nonempty := by
      refine ⟨f zbar, ⟨zbar, ?_, rfl⟩⟩
      constructor <;> linarith
    have hbelow : BddBelow values := by
      refine ⟨a - ε / 2, ?_⟩
      rintro x ⟨u, hu, rfl⟩
      exact (hwindow u hu).1.le
    have hlow : a - ε / 2 ≤ sInf values := by
      apply le_csInf hnonempty
      rintro x ⟨u, hu, rfl⟩
      exact (hwindow u hu).1.le
    have hcenter : f zbar ∈ values := by
      refine ⟨zbar, ?_, rfl⟩
      constructor <;> linarith
    have hhigh : sInf values ≤ a :=
      csInf_le hbelow (by simpa [a] using hcenter)
    have habs : |sInf values - a| ≤ ε / 2 := by
      rw [abs_le]
      constructor <;> linarith
    dsimp [values] at habs
    have hhalf : ε / 2 < ε := by linarith
    exact lt_of_le_of_lt habs hhalf
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hε : 0 < zbar * (1 - zbar) ^ 2 - b := sub_pos.mpr hb
    have ha : a = zbar * (1 - zbar) ^ 2 := by
      dsimp [a, f]
    obtain ⟨δ, hδ, hbound⟩ := hnear
      (zbar * (1 - zbar) ^ 2 - b) hε
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have habs := abs_lt.mp (hbound r hr.1 hr.2)
    rw [ha] at habs
    exact (by linarith : b < sInf (f '' Icc (zbar - 2 * r) (zbar + r)))
  · intro b hb
    have hε : 0 < b - zbar * (1 - zbar) ^ 2 := sub_pos.mpr hb
    have ha : a = zbar * (1 - zbar) ^ 2 := by
      dsimp [a, f]
    obtain ⟨δ, hδ, hbound⟩ := hnear
      (b - zbar * (1 - zbar) ^ 2) hε
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have habs := abs_lt.mp (hbound r hr.1 hr.2)
    rw [ha] at habs
    exact (by linarith : sInf (f '' Icc (zbar - 2 * r) (zbar + r)) < b)

theorem diagonalAminus_tendsto
    (ρ γ zbar : ℝ) (hρ : 0 < ρ) (hγ : 0 < γ) (hzbar : 0 < zbar) :
    Tendsto (fun r : ℝ => diagonalAminus ρ γ zbar r)
      (𝓝[>] (0 : ℝ))
      (𝓝 (diagonalSpeedFactor ρ γ zbar)) := by
  have hGammaCont : ContinuousAt (Gamma ρ γ) zbar := by
    have hpow : ContinuousAt (fun z : ℝ => Real.rpow z (2 * γ)) zbar :=
      continuousAt_id.rpow_const (Or.inl (ne_of_gt hzbar))
    change ContinuousAt
      (fun z : ℝ => (γ * Real.rpow ρ γ) * Real.rpow z (2 * γ)) zbar
    exact continuousAt_const.mul hpow
  have hrzero : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hshift : Tendsto (fun r : ℝ => zbar - r)
      (𝓝[>] (0 : ℝ)) (𝓝 zbar) := by
    simpa using tendsto_const_nhds.sub hrzero
  have hGamma : Tendsto (fun r : ℝ => Gamma ρ γ (zbar - r))
      (𝓝[>] (0 : ℝ)) (𝓝 (Gamma ρ γ zbar)) :=
    hGammaCont.tendsto.comp hshift
  have hweight := diagonalWeightInf_tendsto zbar
  have hproduct : Tendsto
      (fun r : ℝ => Gamma ρ γ (zbar - r) *
        sInf ((fun u : ℝ => u * (1 - u) ^ 2) ''
          Icc (zbar - 2 * r) (zbar + r)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Gamma ρ γ zbar * (zbar * (1 - zbar) ^ 2))) :=
    hGamma.mul hweight
  simpa [diagonalAminus, diagonalSpeedFactor, Gamma, mul_assoc,
    mul_left_comm, mul_comm] using hproduct

theorem diagonalUpperCoefficient_tendsto
    (S τ ρ η γ m₀ zbar m₁ : ℝ)
    (hS : 0 < S) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁) :
    Tendsto (fun r : ℝ => Real.pi /
      (S * diagonalAminus ρ γ zbar r *
        Real.sqrt (RtauBminus τ ρ η γ zbar r)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (κStar S zbar (Gamma ρ γ zbar)
        (ghostCurvature τ ρ η γ zbar)) ) := by
  have hzbar : 0 < zbar :=
    lt_trans hghost.m₀_pos hghost.m₀_lt_zbar
  have hA := diagonalAminus_tendsto ρ γ zbar hρ hγ hzbar
  have hB := (simpleGhost_Rtau_curvature_coefficients_tendsto
    τ ρ η γ m₀ zbar m₁ hρ hη hghost).1
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hB
  have hdenom : Tendsto
      (fun r : ℝ => S * (diagonalAminus ρ γ zbar r *
        Real.sqrt (RtauBminus τ ρ η γ zbar r)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (S * (diagonalSpeedFactor ρ γ zbar *
        Real.sqrt (ghostCurvature τ ρ η γ zbar)))) :=
    (hA.mul hroot).const_mul S
  have hdenompos : 0 <
      S * (diagonalSpeedFactor ρ γ zbar *
        Real.sqrt (ghostCurvature τ ρ η γ zbar)) := by
    have hfactor := diagonalSpeedFactor_pos ρ γ zbar hρ hγ hzbar
      (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)
    exact mul_pos hS (mul_pos hfactor
      (Real.sqrt_pos.2 hghost.curvature_pos))
  have hquot := (tendsto_const_nhds : Tendsto
      (fun _ : ℝ => Real.pi) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi)).div
        hdenom (ne_of_gt hdenompos)
  have hfun :
      (fun r : ℝ => Real.pi /
        (S * (diagonalAminus ρ γ zbar r *
          Real.sqrt (RtauBminus τ ρ η γ zbar r)))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun r : ℝ => Real.pi /
        (S * diagonalAminus ρ γ zbar r *
          Real.sqrt (RtauBminus τ ρ η γ zbar r))) := by
    filter_upwards [] with r
    congr 1
    ring
  have hquot' := Filter.Tendsto.congr' hfun hquot
  simpa [κStar, diagonalSpeedFactor, Gamma, mul_assoc,
    mul_left_comm, mul_comm] using hquot'

/-- The extended-real supremum, represented as a real `sSup`, of actual
Theorem 10.3 first-hitting times over the manuscript-admissible initial set. -/
noncomputable def theorem103AdmissiblePassageTimeSup
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 < γ) : ℝ :=
  sSup ((fun p₀ : ℝ × ℝ =>
    theorem103PassageTime S τ ρ η γ m₁ zbar eps p₀
      hS hτ hτ1 hρ hρ1 hη hη1 hγ) ''
    {p₀ | p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1 ∧
      m₀ ≤ p₀.1 ∧ m₀ ≤ p₀.2})

theorem theorem103AdmissiblePassageTimeSup_le
    (S τ ρ η γ m₀ zbar m₁ eps r : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 < eps)
    (hr : 0 < r)
    (hrle : r ≤ simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) :
    theorem103AdmissiblePassageTimeSup S τ ρ η γ m₀ zbar m₁ eps
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ ≤
      simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r +
        Real.pi /
          (S * diagonalAminus ρ γ zbar r *
            Real.sqrt (RtauBminus τ ρ η γ zbar r * eps)) := by
  simpa [theorem103AdmissiblePassageTimeSup] using
    theorem103Trajectory_uniform_passage_time_sup_le
      S τ ρ η γ m₀ zbar m₁ eps r hτ hτ1 hρ hρ1 hη hη1
      hγ hγ1 hghost hS heps hr hrle

theorem theorem103AdmissiblePassageTimeSup_liminf_lower
    (S τ ρ η γ m₀ zbar m₁ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) :
    ∀ c, c < κStar S zbar (Gamma ρ γ zbar)
        (ghostCurvature τ ρ η γ zbar) →
      ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ),
        c ≤ Real.sqrt eps *
          theorem103AdmissiblePassageTimeSup S τ ρ η γ m₀ zbar m₁ eps
            hS.le hτ hτ1 hρ hρ1 hη hη1 hγ := by
  let r := simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  have hr : 0 < r :=
    (simpleGhostPassageRadius_spec τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost).1
  have hp₀ : (m₀, m₀).1 ∈ Ioo 0 1 ∧
      (m₀, m₀).2 ∈ Ioo 0 1 ∧ m₀ ≤ (m₀, m₀).1 ∧ m₀ ≤ (m₀, m₀).2 := by
    have hm₀lt1 : m₀ < 1 :=
      lt_trans hghost.m₀_lt_zbar
        (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)
    exact ⟨⟨hghost.m₀_pos, hm₀lt1⟩, ⟨hghost.m₀_pos, hm₀lt1⟩,
      le_rfl, le_rfl⟩
  have hscalar := diagonalPassageDuration_ge_kappa_eventually
    S τ ρ η γ m₀ zbar m₁ hS hρ hρ1.le hγ hγ1 hη hghost
  intro c hc
  filter_upwards [hscalar c hc, eventually_mem_nhdsWithin] with eps hscalar heps
  have hactual := theorem103Trajectory_diagonal_passage_time_eq
    S τ ρ η γ m₀ zbar m₁ eps hτ hτ1 hρ hρ1 hη hη1
    hγ hγ1 hghost hS heps
  let values := (fun p₀ : ℝ × ℝ =>
    theorem103PassageTime S τ ρ η γ m₁ zbar eps p₀
      hS.le hτ hτ1 hρ hρ1 hη hη1 hγ) ''
    {p₀ | p₀.1 ∈ Ioo 0 1 ∧ p₀.2 ∈ Ioo 0 1 ∧
      m₀ ≤ p₀.1 ∧ m₀ ≤ p₀.2}
  let bound := simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r +
    Real.pi /
      (S * diagonalAminus ρ γ zbar r *
        Real.sqrt (RtauBminus τ ρ η γ zbar r * eps))
  have hvaluesBound : ∀ y, y ∈ values → y ≤ bound := by
    intro y hy
    rcases hy with ⟨p₀, hp₀', rfl⟩
    dsimp [bound]
    exact theorem103Trajectory_passage_time_le
      S τ ρ η γ m₀ zbar m₁ eps r p₀ hτ hτ1 hρ hρ1 hη hη1
      hγ hγ1 hghost hS heps ⟨hp₀'.1, hp₀'.2.1⟩
      hp₀'.2.2.1 hp₀'.2.2.2 hr (by dsimp [r]; exact le_rfl)
  have hvaluesBdd : BddAbove values := ⟨bound, hvaluesBound⟩
  have hdiagmem :
      theorem103PassageTime S τ ρ η γ m₁ zbar eps (m₀, m₀)
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ ∈ values :=
    ⟨(m₀, m₀), hp₀, rfl⟩
  have hdiagle :
      diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps ≤ sSup values := by
    rw [← hactual]
    exact le_csSup hvaluesBdd hdiagmem
  have hscaled :
      Real.sqrt eps * diagonalPassageDuration S τ ρ η γ m₀ zbar m₁ eps ≤
        Real.sqrt eps * sSup values :=
    mul_le_mul_of_nonneg_left hdiagle (Real.sqrt_nonneg eps)
  exact hscalar.trans (by
    simpa [theorem103AdmissiblePassageTimeSup, values] using hscaled)

private theorem RtauBminus_pos_of_simpleGhost_radius
    (τ ρ η γ m₀ zbar m₁ r : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hr : 0 < r)
    (hrle : r ≤ simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) :
    0 < RtauBminus τ ρ η γ zbar r := by
  have hrad := simpleGhostPassageRadius_spec τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  have hlocal := simpleGhostLocalRadius_spec τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  rcases hlocal with ⟨_, hm₀left, hm₁right, hconcave, _, _, _, _⟩
  have hrLocal : r ≤ simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost :=
    le_trans hrle hrad.2.1
  have hleft : 0 < zbar - 2 * r := by
    have hm₀left' : m₀ < zbar - 2 *
        simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
          hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost := hm₀left
    nlinarith [hghost.m₀_pos, hrLocal]
  have hright : zbar + r < 1 := by
    have hm₁right' : zbar + 2 *
        simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
          hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost < m₁ := hm₁right
    nlinarith [hghost.m₁_lt_one, hrLocal]
  have hwindow : Icc (zbar - r) (zbar + r) ⊆ Ioo 0 1 := by
    intro u hu
    constructor <;> nlinarith [hleft, hright, hu.1, hu.2]
  have hcont := RtauCurvatureMagnitude_continuousOn
    τ ρ η γ (zbar - r) (zbar + r) hρ hη hwindow
  have hnonempty : (Icc (zbar - r) (zbar + r)).Nonempty :=
    ⟨zbar, ⟨by linarith, by linarith⟩⟩
  have hcurv : ∀ u ∈ Icc (zbar - r) (zbar + r),
      0 < RtauCurvatureMagnitude τ ρ η γ u := by
    intro u hu
    have huabs : |u - zbar| ≤ r := by
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2]
    have huconcave : deriv (deriv (fun z : ℝ => Rtau τ ρ η γ z)) u < 0 :=
      hconcave u (le_trans huabs (by nlinarith [hrLocal]))
    unfold RtauCurvatureMagnitude
    exact abs_pos.mpr (ne_of_lt huconcave)
  have hInf : 0 < sInf
      (RtauCurvatureMagnitude τ ρ η γ ''
        Icc (zbar - r) (zbar + r)) :=
    compact_positive_sInf_image isCompact_Icc hnonempty hcont hcurv
  unfold RtauBminus
  exact mul_pos (by norm_num) hInf

private theorem sqrt_scaled_upper_term
    (S A B K eps : ℝ) (hS : 0 < S) (hA : 0 < A)
    (hB : 0 < B) (heps : 0 < eps) :
    Real.sqrt eps *
        (K + Real.pi / (S * A * Real.sqrt (B * eps))) =
      Real.sqrt eps * K + Real.pi / (S * A * Real.sqrt B) := by
  rw [Real.sqrt_mul (le_of_lt hB)]
  have hsqrtEps : 0 < Real.sqrt eps := Real.sqrt_pos.2 heps
  have hsqrtB : 0 < Real.sqrt B := Real.sqrt_pos.2 hB
  field_simp [ne_of_gt hS, ne_of_gt hA, ne_of_gt hsqrtEps,
    ne_of_gt hsqrtB]
  <;> ring

/-- Fixed-radius scaled upper estimate, with the exact manuscript
coefficient of `sqrt eps` isolated. -/
theorem theorem103AdmissiblePassageTimeSup_limsup_fixed_radius
    (S τ ρ η γ m₀ zbar m₁ r : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (hr : 0 < r)
    (hrle : r ≤ simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) :
    ∀ c, Real.pi /
        (S * diagonalAminus ρ γ zbar r *
          Real.sqrt (RtauBminus τ ρ η γ zbar r)) < c →
      ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ),
        Real.sqrt eps *
          theorem103AdmissiblePassageTimeSup S τ ρ η γ m₀ zbar m₁ eps
            hS.le hτ hτ1 hρ hρ1 hη hη1 hγ < c := by
  have hrad := simpleGhostPassageRadius_spec τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  have hleft : 0 < zbar - 2 * r := by
    have hm₀left := (simpleGhostLocalRadius_spec τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost).2.1
    have hm₀lt : m₀ < zbar - 2 *
        simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
          hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost := hm₀left
    have hrLocal : r ≤ simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
        hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost :=
      le_trans hrle hrad.2.1
    nlinarith [hghost.m₀_pos, hrLocal]
  have hright : zbar + r < 1 := by
    have hm₁right := (simpleGhostLocalRadius_spec τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost).2.2.1
    have hm₁lt : zbar + 2 *
        simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
          hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost < m₁ := hm₁right
    have hrLocal : r ≤ simpleGhostLocalRadius τ ρ η γ m₀ zbar m₁
        hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost :=
      le_trans hrle hrad.2.1
    nlinarith [hghost.m₁_lt_one, hrLocal]
  have hA : 0 < diagonalAminus ρ γ zbar r :=
    diagonalAminus_pos ρ γ zbar r hρ hγ hr hleft hright
  have hB : 0 < RtauBminus τ ρ η γ zbar r :=
    RtauBminus_pos_of_simpleGhost_radius τ ρ η γ m₀ zbar m₁ r
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost hr hrle
  intro c hc
  let K := simpleGhostK0 S τ ρ η γ m₀ m₁ zbar r
  have hsqrt : Tendsto (fun eps : ℝ => Real.sqrt eps)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun eps : ℝ => eps)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_right nhdsWithin_le_nhds
    simpa [Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hid
  have hsmall : Tendsto (fun eps : ℝ => Real.sqrt eps * K)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [K] using hsqrt.mul_const K
  have hgap : 0 < c -
      Real.pi / (S * diagonalAminus ρ γ zbar r *
        Real.sqrt (RtauBminus τ ρ η γ zbar r)) := sub_pos.mpr hc
  have hevent := hsmall.eventually
    (Iio_mem_nhds hgap)
  filter_upwards [hevent, eventually_mem_nhdsWithin] with eps hterm heps
  have hbound := theorem103AdmissiblePassageTimeSup_le
    S τ ρ η γ m₀ zbar m₁ eps r hτ hτ1 hρ hρ1 hη hη1 hγ hγ1
    hghost hS heps hr hrle
  have hscaled :
      Real.sqrt eps *
          theorem103AdmissiblePassageTimeSup S τ ρ η γ m₀ zbar m₁ eps
            hS.le hτ hτ1 hρ hρ1 hη hη1 hγ ≤
        Real.sqrt eps * K +
          Real.pi / (S * diagonalAminus ρ γ zbar r *
            Real.sqrt (RtauBminus τ ρ η γ zbar r)) := by
    calc
      _ ≤ Real.sqrt eps *
          (K + Real.pi /
            (S * diagonalAminus ρ γ zbar r *
              Real.sqrt (RtauBminus τ ρ η γ zbar r * eps))) :=
        mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg eps)
      _ = _ := sqrt_scaled_upper_term S
        (diagonalAminus ρ γ zbar r) (RtauBminus τ ρ η γ zbar r)
        K eps hS hA hB heps
  have hterm' : Real.sqrt eps * K <
      c - Real.pi / (S * diagonalAminus ρ γ zbar r *
        Real.sqrt (RtauBminus τ ρ η γ zbar r)) := hterm
  linarith

/-- The scaled supremum of the actual planar first-hitting times has the
sharp upper asymptotic bound in Theorem 10.3. The radius is chosen first,
then held fixed while `eps` tends to zero. -/
theorem theorem103AdmissiblePassageTimeSup_limsup_upper
    (S τ ρ η γ m₀ zbar m₁ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) :
    ∀ c, κStar S zbar (Gamma ρ γ zbar)
        (ghostCurvature τ ρ η γ zbar) < c →
      ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ),
        Real.sqrt eps *
          theorem103AdmissiblePassageTimeSup S τ ρ η γ m₀ zbar m₁ eps
            hS.le hτ hτ1 hρ hρ1 hη hη1 hγ < c := by
  have hupperCoeff := diagonalUpperCoefficient_tendsto
    S τ ρ η γ m₀ zbar m₁ hS hρ hρ1.le hγ hγ1 hη hghost
  let r₀ := simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost
  have hr₀ : 0 < r₀ :=
    (simpleGhostPassageRadius_spec τ ρ η γ m₀ zbar m₁
      hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost).1
  intro c hc
  have hcoeff : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      Real.pi / (S * diagonalAminus ρ γ zbar r *
        Real.sqrt (RtauBminus τ ρ η γ zbar r)) < c :=
    hupperCoeff.eventually (Iio_mem_nhds hc)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ≤ r₀ :=
    (eventually_lt_nhds hr₀).filter_mono nhdsWithin_le_nhds |>.mono
      (fun _ hr => le_of_lt hr)
  obtain ⟨r, ⟨hrcoeff, hrle⟩, hr⟩ :=
    (hcoeff.and hsmall).and eventually_mem_nhdsWithin |>.exists
  exact theorem103AdmissiblePassageTimeSup_limsup_fixed_radius
    S τ ρ η γ m₀ zbar m₁ r hτ hτ1 hρ hρ1 hη hη1 hγ hγ1
    hghost hS hr hrle c hrcoeff

/-- Exact sharp asymptotic equality for the actual admissible supremum of
Theorem 10.3 passage times. -/
theorem theorem103AdmissiblePassageTimeSup_tendsto
    (S τ ρ η γ m₀ zbar m₁ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) :
    Tendsto
      (fun eps : ℝ => Real.sqrt eps *
        theorem103AdmissiblePassageTimeSup S τ ρ η γ m₀ zbar m₁ eps
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (κStar S zbar (Gamma ρ γ zbar)
        (ghostCurvature τ ρ η γ zbar))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨c, hac, hck⟩ := exists_between ha
    have hbelow := theorem103AdmissiblePassageTimeSup_liminf_lower
      S τ ρ η γ m₀ zbar m₁ hτ hτ1 hρ hρ1 hη hη1 hγ hγ1
      hghost hS c hck
    filter_upwards [hbelow] with eps heps
    exact lt_of_lt_of_le hac heps
  · intro c hc
    exact theorem103AdmissiblePassageTimeSup_limsup_upper
      S τ ρ η γ m₀ zbar m₁ hτ hτ1 hρ hρ1 hη hη1 hγ hγ1
      hghost hS c hc

#print axioms theorem103AdmissiblePassageTimeSup_liminf_lower
#print axioms theorem103AdmissiblePassageTimeSup_limsup_fixed_radius
#print axioms theorem103AdmissiblePassageTimeSup_limsup_upper
#print axioms theorem103AdmissiblePassageTimeSup_tendsto

#print axioms theorem103Trajectory_lower_invariant_on_Icc
#print axioms theorem103Trajectory_lower_invariant
#print axioms theorem103Trajectory_passage_time_le
#print axioms theorem103Trajectory_firstHitting_attained_of_lower_bounds
#print axioms theorem103Trajectory_passage_time_eq_zero_of_initial
#print axioms theorem103Trajectory_uniform_passage_time_sup_le
#print axioms lowerBarrier
#print axioms lowerBarrier_hasDerivAt
#print axioms logitVectorField_fst_nonneg_on_lower_boundary
#print axioms logitVectorField_snd_nonneg_on_lower_boundary
#print axioms planarVectorField_swap
#print axioms globalPlanarTrajectory_diagonalOn_Icc
#print axioms theorem103Trajectory_diagonal_passage_time_eq


/-! ### Diagonal limit in Theorem 10.3

The manuscript's "Consequently" line also asserts
`lim_{ε→0} √ε · T_ε(m₀, m₀) = κ*`. The two lemmas below state it
separately. The diagonal start is admissible, so its passage time is at most
the admissible supremum. The squeeze then uses the proved diagonal lower
bound and the proved upper bound for the supremum. -/

/-- The diagonal passage time is at most the admissible supremum. The set
of admissible passage times is bounded above by the uniform finite-`eps`
bound, so `le_csSup` applies to a genuine supremum. -/
theorem theorem103DiagonalPassageTime_le_admissibleSup
    (S τ ρ η γ m₀ zbar m₁ eps : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) (heps : 0 < eps) :
    theorem103PassageTime S τ ρ η γ m₁ zbar eps (m₀, m₀)
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ ≤
      theorem103AdmissiblePassageTimeSup S τ ρ η γ m₀ zbar m₁ eps
        hS.le hτ hτ1 hρ hρ1 hη hη1 hγ := by
  have hr := (simpleGhostPassageRadius_spec τ ρ η γ m₀ zbar m₁
    hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost).1
  have hm₀lt1 : m₀ < 1 :=
    lt_trans hghost.m₀_lt_zbar
      (lt_trans hghost.zbar_lt_m₁ hghost.m₁_lt_one)
  unfold theorem103AdmissiblePassageTimeSup
  apply le_csSup
  · refine ⟨simpleGhostK0 S τ ρ η γ m₀ m₁ zbar
        (simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
          hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) +
      Real.pi /
        (S * diagonalAminus ρ γ zbar
            (simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
              hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) *
          Real.sqrt (RtauBminus τ ρ η γ zbar
            (simpleGhostPassageRadius τ ρ η γ m₀ zbar m₁
              hτ hτ1 hρ hρ1 hη hη1 hγ hγ1 hghost) * eps)), ?_⟩
    rintro y ⟨p₀, hp₀, rfl⟩
    exact theorem103Trajectory_passage_time_le
      S τ ρ η γ m₀ zbar m₁ eps _ p₀ hτ hτ1 hρ hρ1 hη hη1
      hγ hγ1 hghost hS heps ⟨hp₀.1, hp₀.2.1⟩ hp₀.2.2.1 hp₀.2.2.2
      hr le_rfl
  · exact ⟨(m₀, m₀),
      ⟨⟨hghost.m₀_pos, hm₀lt1⟩, ⟨hghost.m₀_pos, hm₀lt1⟩, le_rfl, le_rfl⟩,
      rfl⟩

/-- Theorem 10.3, diagonal part: `√ε · T_ε(m₀, m₀) → κ*` as `ε → 0⁺`,
for the passage time of the actual planar trajectory started at
`(m₀, m₀)`. -/
theorem theorem103DiagonalPassageTime_tendsto
    (S τ ρ η γ m₀ zbar m₁ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hghost : SimpleGhost τ ρ η γ m₀ zbar m₁)
    (hS : 0 < S) :
    Tendsto
      (fun eps : ℝ => Real.sqrt eps *
        theorem103PassageTime S τ ρ η γ m₁ zbar eps (m₀, m₀)
          hS.le hτ hτ1 hρ hρ1 hη hη1 hγ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (κStar S zbar (Gamma ρ γ zbar)
        (ghostCurvature τ ρ η γ zbar))) := by
  apply tendsto_order.mpr
  constructor
  · -- Lower direction: the proved liminf bound for the diagonal duration,
    -- transported to the planar passage time.
    intro a ha
    obtain ⟨c, hac, hck⟩ := exists_between ha
    filter_upwards [diagonalPassageDuration_ge_kappa_eventually
        S τ ρ η γ m₀ zbar m₁ hS hρ hρ1.le hγ hγ1 hη hghost c hck,
      eventually_mem_nhdsWithin] with eps hbound heps
    rw [theorem103Trajectory_diagonal_passage_time_eq
      S τ ρ η γ m₀ zbar m₁ eps hτ hτ1 hρ hρ1 hη hη1 hγ hγ1
      hghost hS heps]
    exact lt_of_lt_of_le hac hbound
  · -- Upper direction: diagonal time ≤ admissible supremum, whose scaled
    -- limsup is at most κ*.
    intro c hc
    filter_upwards [theorem103AdmissiblePassageTimeSup_limsup_upper
        S τ ρ η γ m₀ zbar m₁ hτ hτ1 hρ hρ1 hη hη1 hγ hγ1
        hghost hS c hc,
      eventually_mem_nhdsWithin] with eps hsup heps
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left
        (theorem103DiagonalPassageTime_le_admissibleSup
          S τ ρ η γ m₀ zbar m₁ eps hτ hτ1 hρ hρ1 hη hη1 hγ hγ1
          hghost hS heps)
        (Real.sqrt_nonneg eps))
      hsup

end BasinLean
