-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVEmittingBalance
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionReceivingRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteInsertion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterOutgoingReadout
public import TiltedIsing.Impl.RG.TorusFirstStepExternalFourierInversion
import Mathlib.Tactic

/-! # The lift mass of an emitting slot

The signed outgoing weights of one emitting slot of a native history are the entries of the
external quotient value `F` along the outgoing sites, multiplied by the shell units of
`physicalT3OuterOutgoingSiteUnit`. The `ℓ¹` norm over the outgoing sites is exactly
`(√V / N) ‖F‖₁` for a white slot and `(V / √V) ‖F‖₁` for a black slot, where `V` is the
cardinality of the mode quotient and `N` that of the site quotient. These agree, so the product
over a colour balanced emitting word of the lift masses is `‖F‖₁^d`: the volume factors cancel. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => HexCoord ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The `ℓ¹` norm of the external quotient value of the cutoff on the mode quotient. -/
@[expose] noncomputable def uvExternalL1 (T : RGTorusShape) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) : ℝ :=
  ∑ q : Q[T], ‖torusFirstStepActualExternalQuotientValue (T := T) cut y 0 q‖

theorem uvSiteLift_white {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    physicalTorusUVSiteLift cut y r out (whiteVector i) =
      (torusFirstTreesPhysicalSiteVector T cut y (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out (i, 0)).2 := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have h : whiteVector i = (Pi.basisFun ℂ (Fin (2 * n))) ⟨n + i.val, by omega⟩ := by
    rw [Pi.basisFun_apply]
    rfl
  rw [h, physicalTorusUVSiteLift, Module.Basis.constr_basis]
  simp [← show n = Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) from rfl]

theorem uvSiteLift_black {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    physicalTorusUVSiteLift cut y r out (blackVector i) =
      (torusFirstTreesPhysicalSiteVector T cut y (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out (i, 1)).2 := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have h : blackVector i = (Pi.basisFun ℂ (Fin (2 * n))) (i.castLE (by omega)) := by
    rw [Pi.basisFun_apply]
    rfl
  rw [h, physicalTorusUVSiteLift, Module.Basis.constr_basis]
  simp

private theorem uvSum_coloured {Q : Type*} [Fintype Q] [inst : Fintype (Q × Bool)]
    (f : Q → ℝ) (b : Bool) :
    (∑ z : Q × Bool, if z.2 = b then f z.1 else 0) = ∑ z : Q, f z := by
  have h : @Finset.univ _ inst = @Finset.univ _ (instFintypeProd Q Bool) := by
    ext z
    simp
  rw [h]
  cases b <;> simp [Fintype.sum_prod_type]

/-- The modulus of the Fourier normalization is the square root of the mode volume. -/
theorem uvFourierNormalization_norm (T : RGTorusShape) :
    ‖lastModeFourierNormalization T‖ = Real.sqrt (Fintype.card Q[T] : ℝ) := by
  unfold lastModeFourierNormalization
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The modulus of the white shell unit. -/
theorem uvOutgoingUnit_norm_true (T : RGTorusShape) (y : Fin 3 → ℂ) {rB rW : ℝ} (hrB : rB ≠ 0) :
    ‖physicalT3OuterOutgoingSiteUnit T y rB rW true‖ =
      Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] * |rB|) := by
  unfold physicalT3OuterOutgoingSiteUnit
  simp only [ite_true, norm_mul, uvFourierNormalization_norm, norm_inv, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs]
  field_simp

/-- The modulus of the black shell unit. -/
theorem uvOutgoingUnit_norm_false (T : RGTorusShape) (y : Fin 3 → ℂ) {rB rW : ℝ}
    (hrW : rW ≠ 0) (hV : (0 : ℝ) < Fintype.card Q[T]) :
    ‖physicalT3OuterOutgoingSiteUnit T y rB rW false‖ =
      (Fintype.card Q[T] : ℝ) / (Real.sqrt (Fintype.card Q[T] : ℝ) * |rW|) := by
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    rw [show Complex.I * (-(y 2).arg : ℂ) = ((-(y 2).arg : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  unfold physicalT3OuterOutgoingSiteUnit
  simp only [Bool.false_eq_true, ite_false, norm_neg, norm_mul, uvFourierNormalization_norm,
    norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, hg]
  have hs : 0 < Real.sqrt (Fintype.card Q[T] : ℝ) := Real.sqrt_pos.mpr hV
  field_simp

/-- The `ℓ¹` norm over the outgoing sites of a white emitting slot: `(√V / N) ‖F‖₁`. -/
theorem uvLiftMass_white {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℝ} (hr : r ≠ 0) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (i : Fin (Fintype.card X[T])) :
    ∑ j, ‖(physicalTorusUVSiteLift cut y r out (whiteVector i)) j *
        physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
          (r * Real.sqrt cut.cutoff.d.val) (out j).2‖ =
      Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ) * uvExternalL1 T cut y := by
  have hd : 0 < Real.sqrt cut.cutoff.d.val := Real.sqrt_pos.mpr cut.cutoff.d.property
  have hrB : r / Real.sqrt cut.cutoff.d.val ≠ 0 := div_ne_zero hr hd.ne'
  have hN : (0 : ℝ) < Fintype.card X[T] := by exact_mod_cast Fintype.card_pos
  rw [uvSiteLift_white]
  let m := torusFirstStepModeQuotientEquiv T
  let f := torusFirstStepActualExternalQuotientValue (T := T) cut y 0
  let a := m (rgBerezinCoordinateIndex T i)
  let rB := r / Real.sqrt cut.cutoff.d.val
  have hterm (j : Fin (2 * d)) :
      ‖(torusFirstTreesPhysicalSiteVector T cut y rB (r * Real.sqrt cut.cutoff.d.val) out
          (i, 0)).2 j * physicalT3OuterOutgoingSiteUnit T y rB
          (r * Real.sqrt cut.cutoff.d.val) (out j).2‖ =
      if (out j).2 = true then Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ) *
        ‖f (m (out j).1 - a)‖ else 0 := by
    by_cases h : (out j).2 = true
    · have hv : (torusFirstTreesPhysicalSiteVector T cut y rB (r * Real.sqrt cut.cutoff.d.val) out
          (i, 0)).2 j = -(rB : ℂ) * f (m (out j).1 - a) := by
        simp [torusFirstTreesPhysicalSiteVector, h, a, m, f]
      have hu := uvOutgoingUnit_norm_true T y (rB := rB) (rW := r * Real.sqrt cut.cutoff.d.val) hrB
      rw [hv, h]
      simp only [↓reduceIte, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      rw [hu]
      have : |rB| ≠ 0 := abs_ne_zero.mpr hrB
      field_simp
    · simp [torusFirstTreesPhysicalSiteVector, h]
  calc _ = ∑ q : QuotientHexVertex (rgPeriodLattice T.basis), if q.2 = true then
          Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ) * ‖f (m q.1 - a)‖ else 0 := by
        apply Fintype.sum_equiv out
        intro j
        exact hterm j
    _ = Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ) *
          ∑ p : X[T], ‖f (m p - a)‖ := by
        rw [uvSum_coloured (fun p => Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ) *
          ‖f (m p - a)‖) true, ← Finset.mul_sum]
    _ = _ := by
        unfold uvExternalL1
        congr 1
        exact Fintype.sum_equiv (m.toEquiv.trans (Equiv.subRight a)) _ _ (fun _ => rfl)

/-- The `ℓ¹` norm over the outgoing sites of a black emitting slot: `(V / √V) ‖F‖₁`. -/
theorem uvLiftMass_black {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℝ} (hr : r ≠ 0) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (i : Fin (Fintype.card X[T])) :
    ∑ j, ‖(physicalTorusUVSiteLift cut y r out (blackVector i)) j *
        physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
          (r * Real.sqrt cut.cutoff.d.val) (out j).2‖ =
      (Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ) * uvExternalL1 T cut y := by
  have hd : 0 < Real.sqrt cut.cutoff.d.val := Real.sqrt_pos.mpr cut.cutoff.d.property
  have hrW : r * Real.sqrt cut.cutoff.d.val ≠ 0 := mul_ne_zero hr hd.ne'
  have hV : (0 : ℝ) < Fintype.card Q[T] := by
    have : Fintype.card Q[T] = Fintype.card X[T] :=
      Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
    rw [this]; exact_mod_cast Fintype.card_pos
  rw [uvSiteLift_black]
  let m := torusFirstStepModeQuotientEquiv T
  let f := torusFirstStepActualExternalQuotientValue (T := T) cut y 0
  let a := m (rgBerezinCoordinateIndex T i)
  let rW := r * Real.sqrt cut.cutoff.d.val
  have hterm (j : Fin (2 * d)) :
      ‖(torusFirstTreesPhysicalSiteVector T cut y (r / Real.sqrt cut.cutoff.d.val) rW out
          (i, 1)).2 j * physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
          rW (out j).2‖ =
      if (out j).2 = false then (Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ) *
        ‖f (a - m (out j).1)‖ else 0 := by
    by_cases h : (out j).2 = false
    · have hv : (torusFirstTreesPhysicalSiteVector T cut y (r / Real.sqrt cut.cutoff.d.val) rW out
          (i, 1)).2 j = (rW : ℂ) * f (a - m (out j).1) := by
        simp [torusFirstTreesPhysicalSiteVector, h, a, m, f]
      have hu := uvOutgoingUnit_norm_false T y (rB := r / Real.sqrt cut.cutoff.d.val) (rW := rW) hrW hV
      rw [hv, h]
      simp only [↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hu]
      have : |rW| ≠ 0 := abs_ne_zero.mpr hrW
      have hs : 0 < Real.sqrt (Fintype.card Q[T] : ℝ) := Real.sqrt_pos.mpr hV
      field_simp
    ·
      simp [torusFirstTreesPhysicalSiteVector, h]
  calc _ = ∑ q : QuotientHexVertex (rgPeriodLattice T.basis), if q.2 = false then
          (Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ) * ‖f (a - m q.1)‖ else 0 := by
        apply Fintype.sum_equiv out
        intro j
        exact hterm j
    _ = (Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ) *
          ∑ p : X[T], ‖f (a - m p)‖ := by
        rw [uvSum_coloured (fun p => (Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ) *
          ‖f (a - m p)‖) false, ← Finset.mul_sum]
    _ = _ := by
        unfold uvExternalL1
        congr 1
        exact Fintype.sum_equiv (m.toEquiv.trans (Equiv.subLeft a)) _ _ (fun _ => rfl)

/-- The `ℓ¹` mass of the signed outgoing weights of one emitting slot, as a function of its label. -/
@[expose] noncomputable def uvSlotLiftMass {T : RGTorusShape} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (r : ℝ) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (Fintype.card X[T]) × Fin 2) : ℝ :=
  ∑ j, ‖(physicalTorusUVSiteLift cut y r out (physicalTorusOuterWordVector p)) j *
    physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) (out j).2‖

/-- The volume factors of a white and a black slot cancel. -/
theorem uvSlotLiftMass_eq {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℝ} (hr : r ≠ 0) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (Fintype.card X[T]) × Fin 2) :
    uvSlotLiftMass cut y r out p =
      (if p.2 = 0 then Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ)
        else (Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ)) * uvExternalL1 T cut y := by
  unfold uvSlotLiftMass physicalTorusOuterWordVector
  by_cases hp : p.2 = 0
  · simp only [hp, ite_true]
    exact uvLiftMass_white cut y hr out p.1
  · simp only [hp, ite_false]
    exact uvLiftMass_black cut y hr out p.1

/-- The product of the lift masses over a colour balanced emitting word is `‖F‖₁^d`: the volume
factors `V^{±1/2}` cancel in pairs. -/
theorem uvSlotLiftMass_prod_emitting {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    {k n : ℕ} (h : PhysicalTorusOuterHistory J k n) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) {r : ℝ} (hr : r ≠ 0) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) :
    ∏ i : Fin (physicalT3OuterEmittedDegree h),
        uvSlotLiftMass cut y r out (physicalT3OuterEmittingLabel h i) =
      uvExternalL1 T cut y ^ physicalT3OuterEmittedDegree h := by
  have hcard : Fintype.card Q[T] = Fintype.card X[T] :=
    Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  have hV : (0 : ℝ) < Fintype.card Q[T] := by
    rw [hcard]; exact_mod_cast Fintype.card_pos
  have hs : 0 < Real.sqrt (Fintype.card Q[T] : ℝ) := Real.sqrt_pos.mpr hV
  set κ0 : ℝ := Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ) with hκ0
  set κ1 : ℝ := (Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ) with hκ1
  have hκ : κ0 * κ1 = 1 := by
    rw [hκ0, hκ1, ← hcard]
    field_simp
  simp only [uvSlotLiftMass_eq cut y hr out]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hbal := uvEmittingLabel_colour_card_eq h
  have hne : (Finset.univ.filter fun i : Fin (physicalT3OuterEmittedDegree h) =>
      ¬ (physicalT3OuterEmittingLabel h i).2 = 0) =
      Finset.univ.filter fun i : Fin (physicalT3OuterEmittedDegree h) =>
        (physicalT3OuterEmittingLabel h i).2 = 1 := by
    have hfin : ∀ c : Fin 2, (¬ c = 0) ↔ c = 1 := by decide
    exact Finset.filter_congr fun i _ => hfin _
  rw [hne, ← hbal, ← mul_pow, hκ, one_pow, one_mul]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
