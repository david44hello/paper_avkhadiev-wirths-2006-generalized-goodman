-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-! # The generalized Goodman coefficient and derivative bounds
Eleven statements: Conjecture 1, Theorems 1, 2 and 3 of the paper, and that the conformal radius and
the pole parameter are well defined. No statement has a hypothesis from the literature. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Goodman

abbrev Sphere := OnePoint ℂ

def disk : Set ℂ := Metric.ball 0 1

/-- The Taylor coefficient of degree `n` at the origin. Only the values of `g` near `0` matter. -/
def coeff (n : ℕ) (g : ℂ → ℂ) : ℂ := iteratedDeriv n g 0 / n.factorial

/-- A weight: holomorphic in the disk with `|e| ≤ 1`. -/
def IsWeight (e : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ e disk ∧ ∀ z ∈ disk, ‖e z‖ ≤ 1

/-- A Schwarz function: holomorphic in the disk, with values in the disk and `h 0 = 0`. -/
def IsSchwarz (h : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ h disk ∧ MapsTo h disk disk ∧ h 0 = 0

/-- The affine coordinate, with a filler at infinity. Coefficients use it only at finite germs. -/
def finitePart (w : Sphere) : ℂ := (show Option ℂ from w).getD 0

/-- The inverse chart maps its coordinate zero to the point at infinity. -/
def fromRecip (z : ℂ) : Sphere := if z = 0 then OnePoint.infty else (z⁻¹ : ℂ)

def SphereHolomorphicOn (F : ℂ → Sphere) (U : Set ℂ) : Prop :=
  ∀ x ∈ U, ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧
    ((∀ᶠ z in 𝓝 x, F z = (g z : Sphere)) ∨
      (∀ᶠ z in 𝓝 x, F z = fromRecip (g z)))

def SimplePoleAt (F : ℂ → Sphere) (p : ℂ) : Prop :=
  ∃ u : ℂ → ℂ, AnalyticAt ℂ u p ∧ u p = 0 ∧ deriv u p ≠ 0 ∧
    ∀ᶠ z in 𝓝 p, F z = fromRecip (u z)

/-- The class of meromorphic one-to-one functions on the disk with values in the Riemann sphere, a
simple pole at `p`, value `0` and derivative `1` at the origin. -/
def IsM (p : ℝ) (F : ℂ → Sphere) : Prop :=
  SphereHolomorphicOn F disk ∧ InjOn F disk ∧ F (p : ℂ) = OnePoint.infty ∧
  SimplePoleAt F p ∧ F 0 = (0 : ℂ) ∧ deriv (finitePart ∘ F) 0 = 1

def IsRotation (h : ℂ → ℂ) : Prop :=
  ∃ a : ℂ, ‖a‖ = 1 ∧ EqOn h (fun z => a * z) disk

/-- The bound (1) of the paper, the coefficient of the extremal function, also for `p = 1`. -/
def A (p : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n, p ^ (2 * j)) / p ^ (n - 1)

/-- The bound (3) of the paper for the derivatives of order `n`. -/
def D (p r : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, ((n - 1).choose j : ℝ) * r ^ (n - 1 - j) * A p (j + 1)

/-- The extremal function (2) of the paper, `z / ((1 - p z) (1 - z / p))`. -/
def extremal (p : ℝ) (z : ℂ) : Sphere :=
  let den := (1 - (p : ℂ) * z) * (1 - z / (p : ℂ))
  if den = 0 then OnePoint.infty else (z / den : ℂ)

/-- The target domains: open and simply connected on the sphere, with at least two points outside. -/
def IsTarget (U : Set Sphere) : Prop :=
  IsOpen U ∧ IsSimplyConnected U ∧ ∃ a b : Sphere, a ∉ U ∧ b ∉ U ∧ a ≠ b

/-- Holomorphy of a plane-valued map on a spherical open set, in the two standard charts. -/
def HolomorphicFromSphereOn (g : Sphere → ℂ) (U : Set Sphere) : Prop :=
  (∀ z : ℂ, (z : Sphere) ∈ U → AnalyticAt ℂ (fun t : ℂ => g (t : Sphere)) z) ∧
  (OnePoint.infty ∈ U → AnalyticAt ℂ (g ∘ fromRecip) 0)

/-- Disk parametrization with mutually inverse holomorphic maps and a specified finite center. -/
structure CenteredChart (U : Set Sphere) (w : ℂ) where
  forward : ℂ → Sphere
  inverse : Sphere → ℂ
  forward_holo : SphereHolomorphicOn forward disk
  inverse_holo : HolomorphicFromSphereOn inverse U
  forward_maps : MapsTo forward disk U
  inverse_maps : MapsTo inverse U disk
  left_inverse : LeftInvOn inverse forward disk
  right_inverse : LeftInvOn forward inverse U
  center : forward 0 = (w : Sphere)

/-- A plane domain as a subset of the sphere. -/
def planeDomain (Ω : Set ℂ) : Set Sphere := (fun z : ℂ => (z : Sphere)) '' Ω

/-- The conformal radius at a finite point `w` of `U`. A centered chart always exists for the domains
here, and the value does not depend on it (`radius_poleParam_wellDefined`). -/
def radius (U : Set Sphere) (w : ℂ) : ℝ := by
  classical
  exact if h : Nonempty (CenteredChart U w) then
    ‖deriv (finitePart ∘ h.some.forward) 0‖ else 0

/-- Pull back the curvature-minus-four disk distance from the chart center.
For finite center w, the disk formula is artanh of the norm of the other point's preimage. For a
point of `U` it does not depend on the chart either. -/
def hypDistanceFrom (U : Set Sphere) (w : ℂ) (v : Sphere) : ℝ := by
  classical
  exact if h : Nonempty (CenteredChart U w) then
    Real.artanh ‖h.some.inverse v‖ else 0

/-- The parameter `p` of the target: the hyperbolic tangent of the distance to infinity, and `1` for
a target without the point at infinity. -/
def poleParam (U : Set Sphere) (w : ℂ) : ℝ := by
  classical
  exact if OnePoint.infty ∈ U then Real.tanh (hypDistanceFrom U w OnePoint.infty) else 1

/-- `K` is a segment of positive length in the plane, on a line through `w`. -/
def IsSegmentOnLineThrough (K : Set Sphere) (w : ℂ) : Prop :=
  ∃ a b : ℂ, a ≠ b ∧ K = planeDomain (segment ℝ a b) ∧
    ∃ t : ℝ, w = a + (t : ℂ) * (b - a)

/-- The derivative of order `n` at `x`, normalized by the conformal radii `Rs` of the source and `Rt`
of the target, for a map that is finite near its source point `x`. -/
def derivativeRatio (n : ℕ) (G : ℂ → Sphere) (x : ℂ) (Rs Rt : ℝ) : ℝ :=
  Rs^n * ‖iteratedDeriv n (finitePart ∘ G) x‖ / ((n.factorial : ℝ) * Rt)

/-- The source domains: open and simply connected in the plane, and not the whole plane. -/
def IsSource (Ω : Set ℂ) : Prop := IsOpen Ω ∧ IsSimplyConnected Ω ∧ Ω ≠ univ

def diskInverse (x z : ℂ) : ℂ := (z - x) / (1 - star x * z)

/-- The numeral two satisfies the lower bound used by the real numeral instance. -/
theorem halfPlane._proof_1 : (1 + 1 : ℕ).AtLeastTwo :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

attribute [local instance 2000] halfPlane._proof_1 in
def halfPlane : Set ℂ := {z | z.re < 1 / 2}

def extremalTarget (p : ℝ) : Set Sphere := extremal p '' disk

/-- Conjecture 1 of Avkhadiev and Wirths, the generalized Goodman conjecture: for `0 < p < 1`, `f` in the class
`M(p)` (`IsM p f`), a Schwarz function `h` and `n ≥ 1`, the coefficient of `z^n` in `f(h(z))` has modulus at most
`A_n(p)`. -/
theorem unweighted_goodman {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {f : ℂ → Sphere} (hf : IsM p f) {h : ℂ → ℂ} (hh : IsSchwarz h) {n : ℕ} (hn : 1 ≤ n) :
    ‖coeff n (fun z => finitePart (f (h z)))‖ ≤ A p n := by
  sorry

/-- Theorem 1, the bound: the same for `e(z) f(h(z))` with a holomorphic weight `e`, `|e| ≤ 1` in the disk. -/
theorem theorem_one_bound :
  ∀ (p : ℝ), 0 < p → p < 1 → ∀ (f : ℂ → Sphere), IsM p f →
    ∀ h : ℂ → ℂ, IsSchwarz h → ∀ e : ℂ → ℂ, IsWeight e →
    ∀ n : ℕ, 1 ≤ n → ‖coeff n (fun z => e z * finitePart (f (h z)))‖ ≤ A p n := by
  sorry

/-- Theorem 1, equality without a weight for `n ≥ 2`: for `0 < p < 1`, `f` in `M(p)` and a Schwarz function `h`,
equality holds if and only if `f = f_p` in the disk and `h` is a rotation. -/
theorem theorem_one_higher_equality :
  ∀ (p : ℝ), 0 < p → p < 1 → ∀ (f : ℂ → Sphere), IsM p f →
    ∀ h : ℂ → ℂ, IsSchwarz h → ∀ n : ℕ, 2 ≤ n →
    (‖coeff n (fun z => finitePart (f (h z)))‖ = A p n ↔
      EqOn f (extremal p) disk ∧ IsRotation h) := by
  sorry

/-- Theorem 1, equality without a weight for `n = 1`: for `0 < p < 1`, `f` in `M(p)` and a Schwarz function `h`,
equality holds if and only if `h` is a rotation. -/
theorem theorem_one_first_equality :
  ∀ (p : ℝ), 0 < p → p < 1 → ∀ (f : ℂ → Sphere), IsM p f →
    ∀ h : ℂ → ℂ, IsSchwarz h →
    (‖coeff 1 (fun z => finitePart (f (h z)))‖ = A p 1 ↔ IsRotation h) := by
  sorry

/-- The conformal radius and the pole parameter are well defined: every target has a centered
chart at each of its finite points, every such chart gives the same two numbers, the radius is
positive, and the pole parameter lies strictly between `0` and `1` if the target contains infinity.
A source domain is a target, too, so its radius has the same meaning. -/
theorem radius_poleParam_wellDefined :
    (∀ U : Set Sphere, IsTarget U → ∀ w : ℂ, (w : Sphere) ∈ U →
      Nonempty (CenteredChart U w) ∧ ∀ c : CenteredChart U w,
        radius U w = ‖deriv (finitePart ∘ c.forward) 0‖ ∧ 0 < radius U w ∧
        (OnePoint.infty ∈ U → poleParam U w = ‖c.inverse OnePoint.infty‖ ∧
          0 < poleParam U w ∧ poleParam U w < 1)) ∧
    ∀ Ω : Set ℂ, IsSource Ω → IsTarget (planeDomain Ω) := by
  sorry

/-- Theorem 2, the bound: let the target `U` contain infinity, and let `G` be a holomorphic map of the disk into `U`
with `G(0) = w` finite. Then `0 < p < 1`, and the coefficient of order `n ≥ 1` has modulus at most `R(w) A_n(p)`. -/
theorem theorem_two_bound
    {U : Set Sphere} (hU : IsTarget U) (hi : OnePoint.infty ∈ U)
    {G : ℂ → Sphere} {w : ℂ} (hG : SphereHolomorphicOn G disk) (hm : MapsTo G disk U)
    (hw : G 0 = (w : Sphere)) :
    (0 < poleParam U w ∧ poleParam U w < 1) ∧
    ∀ n : ℕ, 1 ≤ n → ‖coeff n (finitePart ∘ G)‖ ≤ radius U w * A (poleParam U w) n := by
  sorry

/-- Theorem 2, equality for `n ≥ 2`, for `U` and `G` as in the bound: it holds if and only if `G` maps the disk
one-to-one onto `U`, and the complement of `U` is a segment on a line through `w = G(0)`. -/
theorem theorem_two_equality
    {U : Set Sphere} (hU : IsTarget U) (hi : OnePoint.infty ∈ U)
    {G : ℂ → Sphere} {w : ℂ} (hG : SphereHolomorphicOn G disk) (hm : MapsTo G disk U)
    (hw : G 0 = (w : Sphere)) {n : ℕ} (hn : 2 ≤ n) :
    ‖coeff n (finitePart ∘ G)‖ = radius U w * A (poleParam U w) n ↔
      BijOn G disk U ∧ IsSegmentOnLineThrough Uᶜ w := by
  sorry

/-- Theorem 3 (a): the bound for a holomorphic map `G` of the disk into a target `U`, with `G(x) = w` finite and `n
≥ 2`. If infinity is not in `U`, then `p = 1`. -/
theorem theorem_three_disk :
  ∀ (U : Set Sphere) (x w : ℂ), IsTarget U → x ∈ disk →
    ∀ G : ℂ → Sphere, SphereHolomorphicOn G disk → MapsTo G disk U →
    G x = (w : Sphere) → ∀ n : ℕ, 2 ≤ n →
      derivativeRatio n G x (radius (planeDomain disk) x) (radius U w) ≤ D (poleParam U w) ‖x‖ n := by
  sorry

/-- Theorem 3 (b): the same for a holomorphic map of a convex plane domain other than the whole plane into a target
`U`. -/
theorem theorem_three_convex :
  ∀ (Ω : Set ℂ) (U : Set Sphere) (x w : ℂ), IsSource Ω → Convex ℝ Ω → x ∈ Ω → IsTarget U →
    ∀ G : ℂ → Sphere, SphereHolomorphicOn G Ω → MapsTo G Ω U →
    G x = (w : Sphere) → ∀ n : ℕ, 2 ≤ n →
      derivativeRatio n G x (radius (planeDomain Ω) x) (radius U w) ≤ D (poleParam U w) 1 n := by
  sorry

/-- Theorem 3 (a) is sharp: for each `0 < p ≤ 1` and each `x` in the disk one map attains equality for all `n ≥ 2`.
-/
theorem theorem_three_disk_extremal :
  ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ x ∈ disk,
  ∃ η : ℂ, ‖η‖ = 1 ∧ (x.im = 0 → 0 ≤ x.re → η = 1) ∧
    let G := fun z => extremal p (η * diskInverse x z)
    IsTarget (extremalTarget p) ∧ SphereHolomorphicOn G disk ∧ MapsTo G disk (extremalTarget p) ∧
    G x = (0 : ℂ) ∧ poleParam (extremalTarget p) 0 = p ∧
    ∀ n : ℕ, 2 ≤ n → derivativeRatio n G x (radius (planeDomain disk) x)
      (radius (extremalTarget p) 0) = D p ‖x‖ n := by
  sorry

/-- Theorem 3 (b) is sharp: for each `0 < p ≤ 1` one map of the half-plane `Re z < 1/2` attains equality at `0` for
all `n ≥ 2`. -/
theorem theorem_three_convex_extremal :
  ∀ p : ℝ, 0 < p → p ≤ 1 →
    let G := fun z : ℂ => extremal p (z / (1-z))
    IsSource halfPlane ∧ Convex ℝ halfPlane ∧ (0 : ℂ) ∈ halfPlane ∧
    IsTarget (extremalTarget p) ∧ SphereHolomorphicOn G halfPlane ∧ MapsTo G halfPlane (extremalTarget p) ∧
    G 0 = (0 : ℂ) ∧ poleParam (extremalTarget p) 0 = p ∧
    ∀ n : ℕ, 2 ≤ n → derivativeRatio n G 0 (radius (planeDomain halfPlane) 0)
      (radius (extremalTarget p) 0) = D p 1 n := by
  sorry

end Goodman
