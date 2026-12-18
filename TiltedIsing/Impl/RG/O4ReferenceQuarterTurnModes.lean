-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceMassCouplingSeries
public import TiltedIsing.Impl.RG.ReferenceDensityBubble
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-! # The adapted quarter-turn on the finite S5 modes

§5.7.1 [`sec:sharp-source-flow`]. The affine turn of antiperiodic mode indices
preserves the radial cutoff and smooth interaction transfer.
A plus leg of chirality `w` carries the character `I * w`.
-/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- The quarter-turn phase of a plus leg. The minus leg has phase one. -/
@[expose] noncomputable def o4TurnPhase (w : ℤˣ) : ℂ := Complex.I * ((w : ℤ) : ℂ)

theorem o4TurnPhase_ne_zero (w : ℤˣ) : o4TurnPhase w ≠ 0 := by
  rcases Int.units_eq_one_or w with rfl | rfl
  · simpa [o4TurnPhase] using Complex.I_ne_zero
  · simpa [o4TurnPhase] using neg_ne_zero.mpr Complex.I_ne_zero

/-- The half-integer shift in the lattice index makes the turn a linear
quarter-turn on the adapted momentum itself. -/
theorem o4AdaptedMode_quarterTurn (L : ℝ) (n : ℤ × ℤ) :
    adaptedMode L (referenceDensityQuarterTurn n) = (-(adaptedMode L n).2, (adaptedMode L n).1) := by
  unfold adaptedMode referenceDensityQuarterTurn
  ext <;> simp only [Int.cast_sub, Int.cast_neg, Int.cast_one] <;> ring

private theorem o4PlaneNorm_turn (q : ℝ × ℝ) : planeNorm (-q.2, q.1) = planeNorm q := by
  unfold planeNorm
  congr 1
  ring

private theorem o4_mem_irModes_iff {b L : ℝ} (hb : 0 < b) (hL : 0 < L) (n : ℤ × ℤ) :
    n ∈ irModes b L ↔ planeNorm (adaptedMode L n) < b := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    by_contra hn
    exact (not_lt_of_ge (le_planeNorm_of_not_mem_irModes hb hL hn)) h

/-- The adapted quarter-turn preserves the retained cutoff mode set. -/
theorem o4QuarterTurn_mem_irModes {b L : ℝ} (hb : 0 < b) (hL : 0 < L) (n : ℤ × ℤ) :
    referenceDensityQuarterTurn n ∈ irModes b L ↔ n ∈ irModes b L := by
  rw [o4_mem_irModes_iff hb hL, o4_mem_irModes_iff hb hL,
    o4AdaptedMode_quarterTurn, o4PlaneNorm_turn]

/-- The quarter-turn permutes the two-block mode labels, leaving chirality
fixed. Both the external and the integrated block use this permutation. -/
@[expose] noncomputable def o4ModeQuarterTurn (b L : ℝ) (hb : 0 < b) (hL : 0 < L) :
    Equiv.Perm (Fin (irDim b L)) :=
  (irEquiv b L).symm.trans
    (((referenceDensityQuarterTurnEquiv.subtypeEquiv
      (fun n => (o4QuarterTurn_mem_irModes hb hL n).symm)).prodCongr (Equiv.refl ℤˣ)).trans
      (irEquiv b L))

private theorem o4ModeQuarterTurn_decode (b L : ℝ) (hb : 0 < b) (hL : 0 < L)
    (i : Fin (irDim b L)) :
    let t := (irEquiv b L).symm i
    (irEquiv b L).symm (o4ModeQuarterTurn b L hb hL i) =
      (⟨referenceDensityQuarterTurn t.1.val,
        (o4QuarterTurn_mem_irModes hb hL t.1.val).mpr t.1.property⟩, t.2) := by
  dsimp only [o4ModeQuarterTurn, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl

/-- Lift a pair permutation to both Grassmann blocks with the indicated plus phases. -/
@[expose] noncomputable def o4TurnGenerators {m : ℕ} (E : Equiv.Perm (Fin m)) (phase : Fin m → ℂ) :
    Gen m →ₗ[ℂ] Gen m :=
  (Pi.basisFun ℂ (Fin (4*m))).constr ℂ fun i =>
    if h : i.val < 2*m then
      let a : Fin m := ⟨i.val / 2, by omega⟩
      let p := decide (i.val % 2 = 1)
      (if p then phase a else 1) • Pi.single (phiIdx (E a) p) 1
    else
      let a : Fin m := ⟨(i.val - 2*m) / 2, by have := i.isLt; omega⟩
      let p := decide (i.val % 2 = 1)
      (if p then phase a else 1) • Pi.single (xiIdx (E a) p) 1

private theorem turnGenerators_phi {m : ℕ} (E : Equiv.Perm (Fin m)) (phase : Fin m → ℂ)
    (a : Fin m) (p : Bool) :
    o4TurnGenerators E phase (Pi.single (phiIdx a p) 1) =
      (if p then phase a else 1) • Pi.single (phiIdx (E a) p) 1 := by
  have hi : (phiIdx a p).val < 2*m := by
    have := a.isLt
    cases p <;> simp only [phiIdx, Bool.false_eq_true, ite_false, ite_true] <;> omega
  rw [← Pi.basisFun_apply, o4TurnGenerators, Module.Basis.constr_basis, dite_eq_left hi]
  have ha : (⟨(phiIdx a p).val / 2, by omega⟩ : Fin m) = a := by
    apply Fin.ext
    cases p <;> simp only [phiIdx, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hp : decide ((phiIdx a p).val % 2 = 1) = p := by
    cases p <;> simp [phiIdx]
  simp only [ha, hp]

private theorem turnGenerators_xi {m : ℕ} (E : Equiv.Perm (Fin m)) (phase : Fin m → ℂ)
    (a : Fin m) (p : Bool) :
    o4TurnGenerators E phase (Pi.single (xiIdx a p) 1) =
      (if p then phase a else 1) • Pi.single (xiIdx (E a) p) 1 := by
  have hi : ¬ (xiIdx a p).val < 2*m := by
    cases p <;> simp only [xiIdx, Bool.false_eq_true, ite_false, ite_true] <;> omega
  rw [← Pi.basisFun_apply, o4TurnGenerators, Module.Basis.constr_basis, dite_eq_right hi]
  have ha : (⟨((xiIdx a p).val - 2*m) / 2, by have := (xiIdx a p).isLt; omega⟩ : Fin m) = a := by
    apply Fin.ext
    cases p <;> simp only [xiIdx, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hp : decide ((xiIdx a p).val % 2 = 1) = p := by
    cases p <;> simp [xiIdx, Nat.add_mod]
  simp only [ha, hp]

/-- The quarter-turn of the finite Grassmann algebra uses one rotation on
each of the two blocks. The ordering signs are carried by the exterior
algebra map. -/
@[expose] noncomputable def o4ExteriorQuarterTurn (b L : ℝ) (hb : 0 < b) (hL : 0 < L) :
    Alg (irDim b L) →ₐ[ℂ] Alg (irDim b L) :=
  ExteriorAlgebra.map (o4TurnGenerators (o4ModeQuarterTurn b L hb hL)
    (fun a => o4TurnPhase ((irEquiv b L).symm a).2))

/-- The rotation sends an external leg to the rotated mode, with its
chiral phase on the plus leg. -/
theorem o4ExteriorQuarterTurn_phiMode (b L : ℝ) (hb : 0 < b) (hL : 0 < L)
    (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    o4ExteriorQuarterTurn b L hb hL (phiMode b L p n w) =
      (if p then o4TurnPhase w else 1) • phiMode b L p (referenceDensityQuarterTurn n) w := by
  classical
  unfold phiMode
  by_cases hn : n ∈ irModes b L
  · have hr := (o4QuarterTurn_mem_irModes hb hL n).mpr hn
    rw [dite_eq_left hn, dite_eq_left hr]
    simp only [phi, gen, o4ExteriorQuarterTurn, ExteriorAlgebra.map_apply_ι, turnGenerators_phi,
      Equiv.symm_apply_apply, map_smul]
    have he : o4ModeQuarterTurn b L hb hL (irEquiv b L (⟨n, hn⟩, w)) =
        irEquiv b L (⟨referenceDensityQuarterTurn n, hr⟩, w) := by
      apply (irEquiv b L).symm.injective
      simp only [o4ModeQuarterTurn_decode, Equiv.symm_apply_apply]
    rw [he]
  · have hr : referenceDensityQuarterTurn n ∉ irModes b L :=
      fun h => hn ((o4QuarterTurn_mem_irModes hb hL n).mp h)
    rw [dite_eq_right hn, dite_eq_right hr, map_zero, smul_zero]

/-- The integrated leg has the same phase and mode permutation as its
external counterpart. -/
theorem o4ExteriorQuarterTurn_xi (b L : ℝ) (hb : 0 < b) (hL : 0 < L)
    (p : Bool) (a : Fin (irDim b L)) :
    o4ExteriorQuarterTurn b L hb hL (xi p a) =
      (if p then o4TurnPhase ((irEquiv b L).symm a).2 else 1) •
        xi p (o4ModeQuarterTurn b L hb hL a) := by
  simp only [xi, gen, o4ExteriorQuarterTurn, ExteriorAlgebra.map_apply_ι,
    turnGenerators_xi, map_smul]

/-- The full Gaussian transfer weight is invariant under rotation of
both momenta. The statement applies to the actual bare vertex. -/
theorem o4GaussianTransfer_quarterTurn (D : AdaptedInfraredCutoffData) (L : ℝ) (n k : ℤ × ℤ) :
    Real.exp (-(planeNorm (adaptedMode L (referenceDensityQuarterTurn n) -
      adaptedMode L (referenceDensityQuarterTurn k)))^2 / (4 * o4Det D)) =
    Real.exp (-(planeNorm (adaptedMode L n - adaptedMode L k))^2 / (4 * o4Det D)) := by
  rw [o4AdaptedMode_quarterTurn, o4AdaptedMode_quarterTurn]
  have he : (-(adaptedMode L n).2, (adaptedMode L n).1) -
      (-(adaptedMode L k).2, (adaptedMode L k).1) =
      (-(adaptedMode L n - adaptedMode L k).2, (adaptedMode L n - adaptedMode L k).1) := by
    ext <;> simp <;> ring
  rw [he, o4PlaneNorm_turn]

/-- The affine rotation preserves the signed momentum equation at a
smooth quartic vertex. -/
theorem o4QuarterTurn_transfer (n d k : ℤ × ℤ) :
    referenceDensityQuarterTurn (n - d + k) =
      referenceDensityQuarterTurn n - referenceDensityQuarterTurn d + referenceDensityQuarterTurn k := by
  unfold referenceDensityQuarterTurn
  ext <;> simp <;> ring

private theorem o4QuarterTurn_sum {A : Type*} [AddCommMonoid A] {b L : ℝ}
    (hb : 0 < b) (hL : 0 < L) (f : ℤ × ℤ → A) :
    (∑ n ∈ irModes b L, f (referenceDensityQuarterTurn n)) =
      ∑ n ∈ irModes b L, f n := by
  apply Finset.sum_bij (fun n _ => referenceDensityQuarterTurn n)
  · intro n hn
    exact (o4QuarterTurn_mem_irModes hb hL n).mpr hn
  · intro n _ k _ he
    exact referenceDensityQuarterTurnEquiv.injective he
  · intro n hn
    obtain ⟨k, hk⟩ := referenceDensityQuarterTurnEquiv.surjective n
    change referenceDensityQuarterTurn k = n at hk
    exact ⟨k, (o4QuarterTurn_mem_irModes hb hL k).mp (hk.symm ▸ hn), hk⟩
  · intro n _
    rfl

/-- The actual unit insertion has the plus-leg rotation phase, including
for either choice of chirality in the minus slot. -/
theorem o4ExteriorQuarterTurn_unitBilinear (b L : ℝ) (hb : 0 < b) (hL : 0 < L)
    (a : O4SourceLabel) :
    o4ExteriorQuarterTurn b L hb hL (o4UnitBilinear b L a) =
      o4TurnPhase a.1 • o4UnitBilinear b L a := by
  simp only [o4UnitBilinear, map_smul, map_sum, map_mul, o4ExteriorQuarterTurn_phiMode,
    Bool.false_eq_true, ite_true, ite_false, one_smul, smul_mul_assoc, ← Finset.smul_sum]
  rw [o4QuarterTurn_sum hb hL (fun n => phiMode b L true n a.1 * phiMode b L false n a.2)]
  exact smul_comm _ _ _

private theorem o4TurnPhase_mul_opposite : o4TurnPhase 1 * o4TurnPhase (-1) = 1 := by
  rw [show o4TurnPhase 1 = Complex.I by simp [o4TurnPhase],
    show o4TurnPhase (-1) = -Complex.I by simp [o4TurnPhase], mul_neg, Complex.I_mul_I, neg_neg]

/-- The actual smooth interaction is invariant before Wick integration.
The opposite chiral phases cancel and the affine momentum constraint
and all three retained-mode sums are preserved. -/
theorem o4ExteriorQuarterTurn_gaussianVertex (D : AdaptedInfraredCutoffData) (g : ℝ)
    (N : ℕ) (L : ℝ) (hL : 0 < L) :
    let b := o4UVRadius D N
    let hb : 0 < b := mul_pos (by positivity) (gmt20MatchingRadius_pos D)
    o4ExteriorQuarterTurn b L hb hL (o4GaussianVertex D g N L) = o4GaussianVertex D g N L := by
  intro b hb
  let F (a d k : ℤ × ℤ) : Alg (irDim b L) :=
    (Real.exp (-(planeNorm (adaptedMode L a - adaptedMode L d))^2 / (4 * o4Det D)) : ℂ) •
      (phiMode b L true a 1 * phiMode b L false d 1 *
        phiMode b L true k (-1) * phiMode b L false (a-d+k) (-1))
  let T := o4ExteriorQuarterTurn b L hb hL
  let R := referenceDensityQuarterTurn
  change T ((((g / o4Det D : ℝ) : ℂ) / (L : ℂ)^6) •
    ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ k ∈ irModes b L, F a d k) =
    (((g / o4Det D : ℝ) : ℂ) / (L : ℂ)^6) •
    ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ k ∈ irModes b L, F a d k
  rw [map_smul]
  congr 1
  simp only [map_sum]
  calc
    _ = ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ k ∈ irModes b L, F (R a) (R d) (R k) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro k _
      simp only [F, T, R, map_smul, map_mul, o4ExteriorQuarterTurn_phiMode,
        Bool.false_eq_true, ite_true, ite_false, one_smul, smul_mul_assoc, mul_smul_comm,
        smul_smul, o4TurnPhase_mul_opposite, o4QuarterTurn_transfer, o4GaussianTransfer_quarterTurn]
      rw [show o4TurnPhase (-1) * o4TurnPhase 1 = 1 by
        rw [mul_comm, o4TurnPhase_mul_opposite], mul_one]
    _ = _ := by
      dsimp only [R]
      have hk (a d : ℤ × ℤ) := o4QuarterTurn_sum hb hL (F a d)
      have hd (a : ℤ × ℤ) := o4QuarterTurn_sum hb hL (fun d => ∑ k ∈ irModes b L, F a d k)
      have ha := o4QuarterTurn_sum hb hL (fun a => ∑ d ∈ irModes b L, ∑ k ∈ irModes b L, F a d k)
      simp only [hk, hd, ha]

private theorem o4Dispersion_quarterTurn (P : GMT20Parameters) (L : ℝ) (n : ℤ × ℤ) (w : ℤˣ) :
    P.dispersion w (P.modeMomentum L (referenceDensityQuarterTurn n)) =
      o4TurnPhase w * P.dispersion w (P.modeMomentum L n) := by
  simp only [modeMomentum, dispersion_chart, o4AdaptedMode_quarterTurn, o4TurnPhase]
  rcases Int.units_eq_one_or w with rfl | rfl <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private theorem o4IrCutoff_quarterTurn (P : GMT20Parameters) (b L : ℝ)
    (n : ℤ × ℤ) (j : ℕ) :
    P.irCutoff b j (adaptedMode L (referenceDensityQuarterTurn n)) =
      P.irCutoff b j (adaptedMode L n) := by
  simp only [irCutoff, o4AdaptedMode_quarterTurn, o4PlaneNorm_turn]

private theorem o4TurnPhase_mul_div (w : ℤˣ) (x y : ℂ) :
    o4TurnPhase w * (x / (o4TurnPhase w * y)) = x / y := by
  by_cases hy : y = 0
  · simp [hy]
  · field_simp [o4TurnPhase_ne_zero, hy]

/-- The phase on the rotated plus generator exactly cancels the change
of the actual UV contraction. -/
theorem o4GaussianUVCovariance_quarterTurn
    (D : AdaptedInfraredCutoffData) (N : ℕ) (L : ℝ) (hL : 0 < L)
    (i : Fin (irDim (o4UVRadius D N) L)) :
    let b := o4UVRadius D N
    let hb : 0 < b := mul_pos (by positivity) (gmt20MatchingRadius_pos D)
    let w := ((irEquiv b L).symm i).2
    o4TurnPhase w * o4GaussianUVCovariance D N L (o4ModeQuarterTurn b L hb hL i) =
      o4GaussianUVCovariance D N L i := by
  intro b hb w
  have hd := o4ModeQuarterTurn_decode b L hb hL i
  dsimp only at hd
  let P := gmt20MatchingParameters D
  let cov (t : IRPair b L) :=
    let p := adaptedMode L t.1.val
    (L : ℂ)^2 * ((P.irCutoff b 0 p - P.irCutoff b N p : ℝ) : ℂ) /
      P.dispersion t.2 (P.modeMomentum L t.1.val)
  change o4TurnPhase w * cov ((irEquiv b L).symm (o4ModeQuarterTurn b L hb hL i)) =
    cov ((irEquiv b L).symm i)
  rw [hd]
  dsimp only [cov, w]
  rw [o4IrCutoff_quarterTurn, o4IrCutoff_quarterTurn, o4Dispersion_quarterTurn,
    o4TurnPhase_mul_div]

/-- The same compensation holds for every absorbed shell and every
scalar absorption increment used in the finite S5 recursion. -/
theorem o4ShellCovariance_quarterTurn (P : GMT20Parameters) (b L : ℝ)
    (hb : 0 < b) (hL : 0 < L) (j : ℕ) (z : ℂ) (i : Fin (irDim b L)) :
    let w := ((irEquiv b L).symm i).2
    o4TurnPhase w * P.shellCovariance b L j z (o4ModeQuarterTurn b L hb hL i) =
      P.shellCovariance b L j z i := by
  intro w
  have hd := o4ModeQuarterTurn_decode b L hb hL i
  dsimp only at hd
  let cov (t : IRPair b L) :=
    (L : ℂ)^2 * P.absorbedShell b j z (adaptedMode L t.1.val) /
      P.dispersion t.2 (P.modeMomentum L t.1.val)
  change o4TurnPhase w * cov ((irEquiv b L).symm (o4ModeQuarterTurn b L hb hL i)) =
    cov ((irEquiv b L).symm i)
  rw [hd]
  dsimp only [cov, w]
  rw [o4Dispersion_quarterTurn, o4TurnPhase_mul_div]
  simp only [absorbedShell, irShell, o4IrCutoff_quarterTurn]

private theorem o4TurnPhase_sq (w : ℤˣ) : o4TurnPhase w ^ 2 = -1 := by
  rcases Int.units_eq_one_or w with rfl | rfl <;>
    simp [o4TurnPhase, Complex.I_sq]

/-- A covariant ordinary kernel has zero centered constant jet. The
two centered gradient components obey the same Dirac phase relation,
by the permutation of the four corners of the actual S5 stencil. -/
theorem o4FiniteLocalValues_quarterTurn_of_readout
    (b L : ℝ) (V : Alg (irDim b L)) (w : ℤˣ)
    (hR : ∀ n : ℤ × ℤ, twoPointKernel b L V (referenceDensityQuarterTurn n) w =
      o4TurnPhase w * twoPointKernel b L V n w) :
    (finiteLocalValues b L V).nu w = 0 ∧
      ((finiteLocalValues b L V).grad w).2 =
        o4TurnPhase w * ((finiteLocalValues b L V).grad w).1 := by
  let read (n : ℤ × ℤ) := twoPointKernel b L V n w
  let c := o4TurnPhase w
  let u := read (0, 0)
  have h₁ : read (-1, 0) = c * u := by simpa [referenceDensityQuarterTurn, c, u, read] using hR (0, 0)
  have h₂ : read (-1, -1) = -u := by
    calc
      _ = c * read (-1, 0) := by simpa [referenceDensityQuarterTurn, c, read] using hR (-1, 0)
      _ = -u := by rw [h₁, ← mul_assoc, ← pow_two, o4TurnPhase_sq, neg_one_mul]
  have h₃ : read (0, -1) = -(c * u) := by
    calc
      _ = c * read (-1, -1) := by simpa [referenceDensityQuarterTurn, c, read] using hR (-1, -1)
      _ = -(c * u) := by rw [h₂, mul_neg]
  let d : ℂ := (L : ℂ) / (4 * Real.pi)
  constructor
  · change (u + read (-1, 0) + read (0, -1) + read (-1, -1)) / 4 = 0
    rw [h₁, h₂, h₃]
    ring
  · change d * (u - read (0, -1) + read (-1, 0) - read (-1, -1)) =
      c * (d * (u - read (-1, 0) + read (0, -1) - read (-1, -1)))
    rw [h₁, h₂, h₃]
    have hsq : c ^ 2 = -1 := o4TurnPhase_sq w
    linear_combination 2 * d * u * hsq

/-- The infinite-period constant and gradient jets used in the finite
restart obey the centered rotation identities whenever the ordinary
period limits exist. This preserves the actual bulk counterterm. -/
theorem o4LimitLocalValues_quarterTurn_of_readout
    (b : ℝ) (V : (L : ℝ) → Alg (irDim b L)) (w : ℤˣ)
    (hV : LocalValuesConverge b V)
    (hR : ∀ᶠ L : ℝ in atTop, ∀ n : ℤ × ℤ,
      twoPointKernel b L (V L) (referenceDensityQuarterTurn n) w =
        o4TurnPhase w * twoPointKernel b L (V L) n w) :
    (limitLocalValues b V).nu w = 0 ∧
      ((limitLocalValues b V).grad w).2 =
        o4TurnPhase w * ((limitLocalValues b V).grad w).1 := by
  have h := hR.mono fun L hL => o4FiniteLocalValues_quarterTurn_of_readout b L (V L) w hL
  constructor
  · change limUnder atTop (fun L => (finiteLocalValues b L (V L)).nu w) = 0
    exact (tendsto_const_nhds.congr' (h.mono fun L he => he.1.symm)).limUnder_eq
  · obtain ⟨X, hX⟩ := hV.2.1 w
    have hY := (hX.const_mul (o4TurnPhase w)).congr' (h.mono fun L he => he.2.symm)
    change limUnder atTop (fun L => ((finiteLocalValues b L (V L)).grad w).2) =
      o4TurnPhase w * limUnder atTop (fun L => ((finiteLocalValues b L (V L)).grad w).1)
    rw [hY.limUnder_eq, hX.limUnder_eq]

/-- The symbol subtracted in the restart transforms with the same
phase as the retained two-leg kernel. -/
theorem o4LocalQuadraticSymbol_quarterTurn_of_jet
    (L : ℝ) (n : ℤ × ℤ) (w : ℤˣ) (ν : ℂ) (grad : ℂ × ℂ)
    (hν : ν = 0) (hg : grad.2 = o4TurnPhase w * grad.1) :
    let p := adaptedMode L n
    let q := adaptedMode L (referenceDensityQuarterTurn n)
    ν + (q.1 : ℂ) * grad.1 + (q.2 : ℂ) * grad.2 =
      o4TurnPhase w * (ν + (p.1 : ℂ) * grad.1 + (p.2 : ℂ) * grad.2) := by
  dsimp only
  rw [o4AdaptedMode_quarterTurn, hν, hg]
  push_cast
  linear_combination -((adaptedMode L n).2 : ℂ) * grad.1 * (o4TurnPhase_sq w)

/-- The actual subtraction on an ordinary rotation-covariant jet is
invariant under the exterior quarter-turn. -/
theorem o4ExteriorQuarterTurn_localQuadratic_of_jet
    (b L : ℝ) (hb : 0 < b) (hL : 0 < L) (ν : ℤˣ → ℂ)
    (grad : ℤˣ → ℂ × ℂ) (hν : ∀ w, ν w = 0)
    (hg : ∀ w, (grad w).2 = o4TurnPhase w * (grad w).1) :
    o4ExteriorQuarterTurn b L hb hL (localQuadratic b L ν grad) =
      localQuadratic b L ν grad := by
  let T := o4ExteriorQuarterTurn b L hb hL
  let R := referenceDensityQuarterTurn
  let J (n : ℤ × ℤ) (w : ℤˣ) :=
    ν w + ((adaptedMode L n).1 : ℂ) * (grad w).1 + ((adaptedMode L n).2 : ℂ) * (grad w).2
  let F (n : ℤ × ℤ) (w : ℤˣ) :=
    J n w • (phiMode b L true n w * phiMode b L false n w)
  change T (((L : ℂ)^2)⁻¹ • ∑ n ∈ irModes b L, ∑ w : ℤˣ, F n w) =
      ((L : ℂ)^2)⁻¹ • ∑ n ∈ irModes b L, ∑ w : ℤˣ, F n w
  simp only [map_smul, map_sum]
  congr 1
  calc
    _ = ∑ n ∈ irModes b L, ∑ w : ℤˣ, F (R n) w := by
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro w _
      have hJ : J (R n) w = o4TurnPhase w * J n w :=
        o4LocalQuadraticSymbol_quarterTurn_of_jet L n w _ _ (hν w) (hg w)
      simp only [F, T, R, map_smul, map_mul, o4ExteriorQuarterTurn_phiMode, Bool.false_eq_true,
        ite_true, ite_false, one_smul, smul_mul_assoc, smul_smul]
      rw [show J (referenceDensityQuarterTurn n) w = o4TurnPhase w * J n w from hJ,
        mul_comm (J n w) (o4TurnPhase w)]
    _ = _ := o4QuarterTurn_sum hb hL (fun n => ∑ w : ℤˣ, F n w)

end TiltedIsing.Impl.RG
