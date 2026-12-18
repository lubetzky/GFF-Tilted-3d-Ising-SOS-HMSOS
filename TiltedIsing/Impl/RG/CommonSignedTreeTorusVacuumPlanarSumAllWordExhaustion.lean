-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordNonprincipalGeometry
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneImageExhaustion

/-! # Signed exhaustion of the corrected plane at positive source order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

private def allWord_vacuumLengthEquiv {m n : ℕ} (h : m = n) :
    BulkVacuumRowIndex n ≃ BulkVacuumRowIndex m where
  toFun := fun ⟨r,d,owner,z,i⟩ => ⟨r,d,fun j => owner (Fin.cast h j),z,i⟩
  invFun := fun ⟨r,d,owner,z,i⟩ => ⟨r,d,fun j => owner (Fin.cast h.symm j),z,i⟩
  left_inv := by rintro ⟨r,d,owner,z,i⟩; subst n; simp only [Fin.cast_eq_self]
  right_inv := by rintro ⟨r,d,owner,z,i⟩; subst n; simp only [Fin.cast_eq_self]

private theorem allWord_hasSum_of_equiv {I J : Type*} (E : I ≃ J)
    (f : I → ℂ) (g : J → ℂ) (he : ∀ u, f u = g (E u)) {d : ℂ} (hg : HasSum g d) :
    HasSum f d := by
  rw [show f = g ∘ E from funext he]
  exact E.hasSum_iff.mpr hg

private theorem allWord_vacuumFibre_hasSum
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (e : SourceWord) {n : ℕ} (hn : 0 < n) (hlen : e.length = n)
    (row : BulkVacuumRowIndex n → ℂ)
    (hEq : ∀ u, row u = bulkVacuumBBFRow g U e (allWord_vacuumLengthEquiv hlen u))
    (hAbs : Summable (fun u => ‖row u‖)) : HasSum row (connectedScalar g U e) := by
  let E := allWord_vacuumLengthEquiv hlen
  have ha : Summable (fun u => ‖bulkVacuumBBFRow g U e u‖) :=
    E.summable_iff.mp (hAbs.congr fun u => congrArg norm (hEq u))
  have he : e ≠ [] := by
    intro h
    rw [h,List.length_nil] at hlen
    exact hn.ne hlen
  have hOriginal : HasSum (bulkVacuumBBFRow g U e) (connectedScalar g U e) :=
    bulkVacuumBBFRows_hasSum_of_summable g U he ha
  exact allWord_hasSum_of_equiv E row (bulkVacuumBBFRow g U e) hEq hOriginal

/-- The all-word absolute estimate gives the signed sum of the genuine
connected BBF rows, simultaneously over their orders and relative images.
Its principal image is the original ordered word. -/
theorem allWord_vacuumImages_hasSum_of_planarEnvelope
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {U B : SourceWord → Raw} {s A L : ℝ}
    (hMass : AllWordPlanarEnvelopeAt g B s A L)
    (hDom : ∀ e n a z, ‖U e n a z‖ ≤ ‖B e n a z‖)
    (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge) :
    let Γ := Fin m → rgPeriodLattice T.basis
    let e (γ : Γ) := List.ofFn (vacuumLiftedSourceEdge T w γ)
    let row (γ : Γ) (u : BulkVacuumRowIndex (m+1)) :=
      let owner (j : Fin (e γ).length) := u.2.2.1 (Fin.cast List.length_ofFn j)
      bulkVacuumBBFRow g U (e γ) ⟨u.1,u.2.1,owner,u.2.2.2⟩
    let read (γ : Γ) := connectedScalar g U (e γ)
    Summable (fun γ => ‖read γ‖) ∧
      (∑' γ, ‖read γ‖) ≤ A * L^(m+1) ∧
      HasSum (fun z : Γ × BulkVacuumRowIndex (m+1) => row z.1 z.2) (∑' γ, read γ) ∧
      (∑' γ, read γ) = connectedScalar g U (List.ofFn w) +
        ∑' γ : {γ : Γ // γ ≠ 0}, read γ.val := by
  intro Γ e row read
  have h := allWord_signedVacuum_mass_le_of_planarEnvelope hMass hDom T w
  have hF := (summable_prod_of_nonneg
    (f := fun z : Γ × BulkVacuumRowIndex (m+1) => ‖row z.1 z.2‖)
    (fun _ => norm_nonneg _)).mp h.1
  have hRead (γ : Γ) : HasSum (row γ) (read γ) := by
    apply allWord_vacuumFibre_hasSum g U (e γ) (Nat.succ_pos m) List.length_ofFn (row γ) _ (hF.1 γ)
    rintro ⟨r,d,owner,z,i⟩
    rfl
  have hOut := imageRows_hasSum_of_summable row read h.1 hRead
  have hLe (γ : Γ) : ‖read γ‖ ≤ ∑' i, ‖row γ i‖ := by
    rw [← (hRead γ).tsum_eq]
    exact norm_tsum_le_tsum_norm (hF.1 γ)
  have hBound := Summable.tsum_le_tsum hLe hOut.1 hF.2
  have hZero : read 0 = connectedScalar g U (List.ofFn w) := by
    simp only [read,e,vacuumLiftedSourceEdge_zero]
  refine ⟨hOut.1,hBound.trans ?_,hOut.2.1,hOut.2.2.trans (congrArg (· + _) hZero)⟩
  exact h.1.tsum_prod.symm.le.trans h.2

private theorem allWord_summable_fixedWeightedSlice {I J : Type*}
    (r : I × J → ℝ) (j : J) {c : ℝ} (hc : c ≠ 0) (f : I → ℝ)
    (hr : Summable r) (he : ∀ i, r (i,j) = c * f i) : Summable f := by
  have hi : Function.Injective (fun i : I => (i,j)) := fun _ _ h => congrArg Prod.fst h
  exact (summable_mul_left_iff hc).mp ((hr.comp_injective hi).congr he)

/-- The emitted field majorant permits the original signed ordered-root
sum at each emitted position and jet word, with all relative source images
on the same carrier. -/
theorem allWord_fieldImages_hasSum_of_planarEnvelope
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {U B : SourceWord → Raw} {s A L : ℝ} (hs : 0 < s)
    (hMass : AllWordPlanarEnvelopeAt g B s A L)
    (hDom : ∀ w n a z i, ‖orderedFieldRoot g U w i n a z‖ ≤
      vacuumPlanarCorrectionRootEnvelope g B w n a z i)
    (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge)
    (k : ℕ) (hk : k = 0 ∨ k = 2) (a : Fin (k+2) → JetLeg) (z : Fin (k+2) → Pt) :
    let Γ := Fin m → rgPeriodLattice T.basis
    let e (γ : Γ) := List.ofFn (vacuumLiftedSourceEdge T w γ)
    let row (γ : Γ) (i : OrderedFieldRoot) := orderedFieldRoot g U (e γ) i (k+2) a z
    let read (γ : Γ) := orderedField g U (e γ) (k+2) a z
    Summable (fun γ => ‖read γ‖) ∧
      HasSum (fun u : Γ × OrderedFieldRoot => row u.1 u.2) (∑' γ, read γ) ∧
      (∑' γ, read γ) = orderedField g U (List.ofFn w) (k+2) a z +
        ∑' γ : {γ : Γ // γ ≠ 0}, read γ.val := by
  intro Γ e row read
  let J := Fin (k+2) → JetLeg × Pt
  let r (u : (Γ × OrderedFieldRoot) × J) :=
    s ^ jetWordOrder (Prod.fst ∘ u.2) *
      ‖orderedFieldRoot g U (e u.1.1) u.1.2 (k+2) (Prod.fst ∘ u.2) (Prod.snd ∘ u.2)‖
  have hBig : Summable r :=
    (allWord_signedField_mass_le_of_planarEnvelope hs.le hMass hDom T w k hk).1
  have habs : Summable (fun u : Γ × OrderedFieldRoot => ‖row u.1 u.2‖) :=
    allWord_summable_fixedWeightedSlice r (fun j => (a j,z j))
      (pow_ne_zero (jetWordOrder a) hs.ne') _ hBig (fun _ => rfl)
  have hF := (summable_prod_of_nonneg (f := fun u : Γ × OrderedFieldRoot => ‖row u.1 u.2‖)
    (fun _ => norm_nonneg _)).mp habs
  have hRead (γ : Γ) : HasSum (row γ) (read γ) :=
    (hF.1 γ).of_norm.hasSum_iff.mpr
      (orderedField_eq_tsum_roots_of_summable g U (e γ) (k+2) a z (hF.1 γ)).symm
  have hOut := imageRows_hasSum_of_summable row read habs hRead
  have hZero : read 0 = orderedField g U (List.ofFn w) (k+2) a z := by
    simp only [read,e,vacuumLiftedSourceEdge_zero]
  exact ⟨hOut.1,hOut.2.1,hOut.2.2.trans (congrArg (· + _) hZero)⟩

/-- The entire nonprincipal affine sum spends one winding factor.
One far labelled source gives the factor while the integrated row
estimate already sums all the other images. -/
theorem allWord_vacuumNonprincipalMass_le_of_spatialEnvelope
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {U B : SourceWord → Raw} {κ s A L : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hMass : AllWordPlanarEnvelopeAt g B s A L)
    (hWeighted : AllWordWeightedVacuumAt g B κ s A L)
    (hDom : ∀ e n a z, ‖U e n a z‖ ≤ ‖B e n a z‖)
    (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge)
    {d : ℝ}
    (hPeriod : ∀ p : rgPeriodLattice T.basis, p ≠ 0 →
      d ≤ ‖rgIntegerDisplacement (selectedPatchFourierCoord p.val)‖)
    (hClose : ∀ i : Fin m,
      ‖rgIntegerDisplacement (selectedPatchFourierCoord (w i.succ).1) -
        rgIntegerDisplacement (selectedPatchFourierCoord (w 0).1)‖ ≤ d/2) :
    let Γ := Fin m → rgPeriodLattice T.basis
    let read (γ : Γ) := connectedScalar g U (List.ofFn (vacuumLiftedSourceEdge T w γ))
    Summable (fun γ : {γ : Γ // γ ≠ 0} => ‖read γ.val‖) ∧
      (∑' γ : {γ : Γ // γ ≠ 0}, ‖read γ.val‖) ≤
        A * L^(m+1) * Real.exp (-κ * Real.sqrt (s * (d/2))) := by
  intro Γ read
  let C := Real.exp (κ * Real.sqrt (s*(d/2)))
  let weight (γ : Γ) := if γ = 0 then 1 else C
  have hC : 0 < C := Real.exp_pos _
  have hw (γ : Γ) : 0 ≤ weight γ := by
    unfold weight
    split
    · exact zero_le_one
    · exact hC.le
  have hCap (γ : Γ) (v : Pt) :
      weight γ ≤ Real.exp (κ * Real.sqrt (s * Metric.diam
        (Set.range fun j =>
          rgIntegerDisplacement (selectedPatchFourierCoord (vacuumLiftedSourceEdge T w γ j).1+v)))) := by
    unfold weight
    split_ifs with hγ
    · exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
          (allWord_nonprincipalImage_diameter_lower_of_periodBound T w hPeriod hClose γ hγ v) hs)) hκ)
  let I := BulkVacuumRowIndex (m+1)
  let e (γ : Γ) := List.ofFn (vacuumLiftedSourceEdge T w γ)
  let row (γ : Γ) (u : I) :=
    bulkVacuumBBFRow g U (e γ)
      ⟨u.1,u.2.1,fun j => u.2.2.1 (Fin.cast List.length_ofFn j),u.2.2.2⟩
  have hAbs : Summable (fun u : Γ × I => ‖row u.1 u.2‖) :=
    (allWord_signedVacuum_mass_le_of_planarEnvelope hMass hDom T w).1
  have hW : Summable (fun u : Γ × I => weight u.1 * ‖row u.1 u.2‖) ∧
      (∑' u : Γ × I, weight u.1 * ‖row u.1 u.2‖) ≤ A*L^(m+1) :=
    allWord_signedVacuum_weightedMass_le_of_planarEnvelope hWeighted hDom T w weight hw hCap
  have hF := (summable_prod_of_nonneg (f := fun u : Γ × I => ‖row u.1 u.2‖)
    (fun _ => norm_nonneg _)).mp hAbs
  let b (γ : Γ) := ∑' i, weight γ * ‖row γ i‖
  have hb : Summable b :=
    ((summable_prod_of_nonneg (f := fun u : Γ × I => weight u.1 * ‖row u.1 u.2‖)
      (fun u => mul_nonneg (hw u.1) (norm_nonneg _))).mp hW.1).2
  have hb₀ (γ : Γ) : 0 ≤ b γ :=
    tsum_nonneg fun _ => mul_nonneg (hw γ) (norm_nonneg _)
  have hRead (γ : Γ) : HasSum (row γ) (read γ) := by
    apply allWord_vacuumFibre_hasSum g U (e γ) (Nat.succ_pos m) List.length_ofFn (row γ) _ (hF.1 γ)
    rintro ⟨r,c,owner,z,i⟩
    rfl
  let S := {γ : Γ // γ ≠ 0}
  have hPoint (γ : S) : ‖read γ.val‖ ≤ C⁻¹ * b γ.val := by
    have hEq : weight γ.val = C := ite_eq_right γ.property
    have hNorm := norm_tsum_le_tsum_norm (hF.1 γ.val)
    rw [(hRead γ.val).tsum_eq] at hNorm
    unfold b
    simp only [hEq,tsum_mul_left, ← mul_assoc, inv_mul_cancel₀ hC.ne',one_mul]
    exact hNorm
  have hMajor : Summable (fun γ : S => C⁻¹ * b γ.val) := (hb.subtype _).mul_left _
  have hS := hMajor.of_nonneg_of_le (fun _ => norm_nonneg _) hPoint
  refine ⟨hS,(hS.tsum_le_tsum hPoint hMajor).trans ?_⟩
  rw [tsum_mul_left]
  have hSub := tsum_comp_le_tsum_of_inj hb hb₀ (Subtype.val_injective : Function.Injective (Subtype.val : S → Γ))
  have hAll : (∑' γ, b γ) ≤ A * L^(m+1) := hW.1.tsum_prod.symm.le.trans hW.2
  calc
    _ ≤ C⁻¹ * (A * L^(m+1)) := mul_le_mul_of_nonneg_left (hSub.trans hAll) (inv_nonneg.mpr hC.le)
    _ = _ := by unfold C; rw [neg_mul, Real.exp_neg, mul_comm]

end TiltedIsing.Impl.RG.Packet3

