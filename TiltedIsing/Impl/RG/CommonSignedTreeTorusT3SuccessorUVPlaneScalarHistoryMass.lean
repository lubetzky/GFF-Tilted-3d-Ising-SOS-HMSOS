-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlanePrepared
public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerChannel
import all TiltedIsing.Impl.RG.CoefficientRgSourceMergerChannel
import TiltedIsing.Impl.RG.CoefficientRgSourceMixedInitialChannel
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneCorrectionHistoryCount
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneCorrectionPinnedVertex
import Mathlib.Tactic

/-! # Absolute mass on the original one-child plane scalar histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge
open scoped ENNReal

/-- Absolute sum before grouping the finite coefficient by its value. -/
@[expose] noncomputable def PhysicalT3PlaneRows.absMass (R : PhysicalT3PlaneRows) : ℝ≥0∞ :=
  ∑ h ∈ @Finset.univ R.Index R.finite, ‖R.amplitude h‖ₑ

theorem PhysicalT3PlaneRows.enorm_total_le_absMass (R : PhysicalT3PlaneRows) :
    ‖R.total‖ₑ ≤ R.absMass := enorm_sum_le _ _

theorem PhysicalT3PlaneRows.absMass_bind {I : Type} [Fintype I]
    (R : I → PhysicalT3PlaneRows) : (bind R).absMass = ∑ i, (R i).absMass := by
  let (i : I) : Fintype (R i).Index := (R i).finite
  exact Fintype.sum_sigma _

private theorem unaryVacuum_tree_length {q : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) (q+q+0))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
    h.1.val.toList.length = 0 := by
  have hc := wickSpanningTrees_card h.1.property
  rw [Finset.length_toList]
  rw [Fintype.card_fin] at hc
  omega

private theorem unaryVacuumVertex_enorm_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {κ s Ci Cg Cp : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    {q : ℕ} (a : GaussianOccurrenceFamily (Fin 1) (q+q+0))
    {S : Finset (Fin (q+q) → JetLeg × Pt)} (v : PhysicalT3ProductionVertex a [] S) :
    let y := physicalT3PlaneChildWord Fin.elim0 Fin.elim0 v 0
    ‖physicalT3PlaneVertexFactor g.value v‖ₑ ≤
      ENNReal.ofReal ((Cg*s)^q / ((a.words 0).length.factorial : ℝ)) *
        ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y)) := by
  intro y
  let z := physicalT3PlaneOccurrences Fin.elim0 Fin.elim0 v
  let h := v.2.2.2
  let C (P : JetKernelOneStepPairingData p) := jetKernelOneStepCovariance P.value v.2.2.1.val
  have hz : (fun i => z (Fin.castAdd 0 i)) = v.2.2.1.val := by
    funext i
    simp only [z, physicalT3PlaneOccurrences, jetKernelOneStepOccurrences, Fin.append_left]
  have hn := sourceRGVacuumChannel_norm_eq_rescaled g G.scale_pos a h z (fun _ _ _ => 1)
  dsimp only at hn
  simp only [hz, jetKernelOneStepInputProduct, norm_mul, Finset.prod_const_one, one_mul] at hn
  rw [Fin.prod_univ_one, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg G.scale_pos.le] at hn
  change s ^ jetWordOrder (Prod.fst ∘ y) *
    ‖renormalizedVertexBBFChannel a (C (sourceRGRescaledPairing g s)) h.1.val h.2.val‖ =
    ‖renormalizedVertexBBFChannel a (C g) h.1.val h.2.val‖ at hn
  have hb := sourceMerger_bbfChannel_norm_le G a h z
  dsimp only at hb
  rw [hz] at hb
  have hpow : (Cg*s)^(q-h.1.val.toList.length) = (Cg*s)^q := by
    exact congrArg (fun n : ℕ => (Cg*s)^n) (by rw [unaryVacuum_tree_length a h, Nat.sub_zero])
  rw [hpow] at hb
  have hp : ‖contractionCovarianceProduct (C (sourceRGRescaledPairing g s)) h.2.val‖ = 1 := by
    have aux {r : ℕ} (hr : r = 0) (u : ContractionHistory q r) :
        ‖contractionCovarianceProduct (C (sourceRGRescaledPairing g s)) u‖ = 1 := by
      subst r
      rw [contractionCovarianceProduct, norm_one]
    exact aux (unaryVacuum_tree_length a h) h.2.val
  change ‖renormalizedVertexBBFChannel a (C (sourceRGRescaledPairing g s)) h.1.val h.2.val‖ ≤
    ‖contractionCovarianceProduct (C (sourceRGRescaledPairing g s)) h.2.val‖ * (Cg*s)^q at hb
  rw [hp, one_mul] at hb
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (div_nonneg
    (pow_nonneg (mul_nonneg G.gram_pos.le G.scale_pos.le) _) (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  unfold physicalT3PlaneVertexFactor
  rw [norm_mul, uvPlaneVertex_emptyWord_normalization, ← hn]
  let d : ℝ := ∏ i : Fin 1, ((a.words i).length.factorial : ℝ)
  change (((Nat.factorial (0+1) : ℕ) : ℝ) * d)⁻¹ * _ ≤ _
  have hd : d = ((a.words 0).length.factorial : ℝ) := Fin.prod_univ_one _
  rw [show Nat.factorial (0+1) = 1 from rfl, Nat.cast_one, one_mul, hd, div_eq_mul_inv]
  calc
    _ ≤ (((a.words 0).length.factorial : ℝ))⁻¹ * (s ^ jetWordOrder (Prod.fst ∘ y) * (Cg*s)^q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (pow_nonneg G.scale_pos.le _)) (by positivity)
    _ = _ := by ring

private theorem unaryVacuumChildWord_injective {q : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) (q+q+0))
    {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (π : Equiv.Perm (Fin 0)) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
    Function.Injective (fun u : S => physicalT3PlaneChildWord Fin.elim0 Fin.elim0
      (⟨Fin.elim0,π,u,h⟩ : PhysicalT3ProductionVertex a [] S) 0) := by
  intro u u' he
  apply Subtype.ext
  funext j
  let k := Fin.castAdd 0 j
  have ho : a.owner k = 0 := Subsingleton.elim _ _
  let i : Fin (a.words 0).length := ho ▸ a.wordSlot k
  have hi : (a.words 0).get i = k := by
    have aux (j : Fin 1) (hj : a.owner k = j) : (a.words j).get (hj ▸ a.wordSlot k) = k := by
      subst j
      exact a.get_wordSlot k
    exact aux 0 ho
  have hEq := congrFun he i
  simp only [physicalT3PlaneChildWord, Function.comp_apply, hi, physicalT3PlaneOccurrences,
    jetKernelOneStepOccurrences, k, Fin.append_left] at hEq
  exact hEq

/-- The one-child scalar datum on its original finite internal window.
The first slot of the complete ordered child word is fixed at the
origin. The bound pays each nested child history separately. -/
private theorem unaryVacuumVertexRows_absMass_le_of_pinnedChild
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {κ s Ci Cg Cp : ℝ} (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    {q n : ℕ} (hn : n = 0) (a : GaussianOccurrenceFamily (Fin 1) (q+q+n))
    (S : Finset (Fin (q+q) → JetLeg × Pt))
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (b : Fin n → JetLeg) (x : Fin n → Pt) (R : PhysicalT3PlaneCoefficientRows)
    (pin : Fin (a.words 0).length) (hPin : pin.val = 0) (B : ℝ≥0∞)
    (hB : (∑' y : {u : Fin (a.words 0).length → JetLeg × Pt // (u pin).2 = 0},
        ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val)) *
          (R [] _ (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)).absMass) ≤ B) :
    (physicalT3PlaneVertexRows a [] S mask g.value
      (PhysicalT3PlaneShellCutoff.scalarChildRows R []) b x).absMass ≤
      ENNReal.ofReal ((Cg*s)^q / ((a.words 0).length.factorial : ℝ)) * B := by
  subst n
  have hb : b = Fin.elim0 := Subsingleton.elim _ _
  have hx : x = Fin.elim0 := Subsingleton.elim _ _
  let V := PhysicalT3ProductionVertex a [] S
  let y (v : V) := physicalT3PlaneChildWord Fin.elim0 Fin.elim0 v 0
  let child (v : V) (i : Fin 1) := physicalT3PlaneVertexChild mask
    (PhysicalT3PlaneShellCutoff.scalarChildRows R []) Fin.elim0 Fin.elim0 v i
  let (v : V) (i : Fin 1) : Fintype (child v i).Index := (child v i).finite
  let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  let C := ENNReal.ofReal ((Cg*s)^q / ((a.words 0).length.factorial : ℝ))
  let mass (u : Fin (a.words 0).length → JetLeg × Pt) :=
    ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ u)) *
      (R [] _ (Prod.fst ∘ u) (Prod.snd ∘ u)).absMass
  let charge (v : V) := if (y v pin).2 = 0 then C * mass (y v) else 0
  have hEmpty : PhysicalT3PlaneRows.empty.absMass = 0 := by
    change (∑ j : PEmpty, ‖(j.elim : ℂ)‖ₑ) = 0
    exact Finset.sum_of_isEmpty _
  have hrow (v : V) : ‖physicalT3PlaneVertexFactor g.value v‖ₑ * (child v 0).absMass ≤ charge v := by
    have hm (hp : (y v pin).2 = 0) :
        ∀ j : Fin (a.words 0).length, j.val = 0 → (y v j).2 = 0 := by
      intro j hj
      simpa only [show j = pin from Fin.ext (hj.trans hPin.symm)] using hp
    have he : subword [] v.1 (0 : Fin 1) = [] := by simp [subword]
    change _ * (if mask 0 (Prod.fst ∘ y v) then
      PhysicalT3PlaneShellCutoff.scalarChildRows R [] 0 (subword [] v.1 0)
        _ (Prod.fst ∘ y v) (Prod.snd ∘ y v)
      else PhysicalT3PlaneRows.empty).absMass ≤ _
    by_cases hMask : mask 0 (Prod.fst ∘ y v)
    · rw [ite_eq_left hMask, he]
      unfold PhysicalT3PlaneShellCutoff.scalarChildRows
      by_cases hp : (y v pin).2 = 0
      · rw [ite_eq_right (fun h => h.2 (hm hp))]
        simp only [charge, ite_eq_left hp, mass]
        rw [← mul_assoc]
        exact mul_le_mul' (unaryVacuumVertex_enorm_le g G a v) le_rfl
      · have hpin : ¬ (∀ j : Fin (a.words 0).length, j.val = 0 →
            ((Prod.snd ∘ y v) j) = 0) := fun h => hp (h pin hPin)
        rw [ite_eq_left ⟨⟨rfl,rfl⟩,hpin⟩, hEmpty, mul_zero]
        exact bot_le
    · rw [ite_eq_right hMask, hEmpty, mul_zero]
      exact bot_le
  have hFinite : (physicalT3PlaneVertexRows a [] S mask g.value
      (PhysicalT3PlaneShellCutoff.scalarChildRows R []) b x).absMass ≤ ∑ v : V, charge v := by
    rw [hb, hx]
    change (∑ z : Σ v : V, (i : Fin 1) → (child v i).Index,
      ‖physicalT3PlaneVertexFactor g.value z.1 * ∏ i, (child z.1 i).amplitude (z.2 i)‖ₑ) ≤ _
    rw [Fintype.sum_sigma]
    apply Finset.sum_le_sum
    intro v _
    change (∑ j : (i : Fin 1) → (child v i).Index,
      ‖physicalT3PlaneVertexFactor g.value v * ∏ i, (child v i).amplitude (j i)‖ₑ) ≤ _
    rw [show (∑ j : (i : Fin 1) → (child v i).Index,
        ‖physicalT3PlaneVertexFactor g.value v * ∏ i, (child v i).amplitude (j i)‖ₑ) =
        ‖physicalT3PlaneVertexFactor g.value v‖ₑ * (child v 0).absMass by
      simp only [Fin.prod_univ_one]
      let e := Equiv.piUnique fun i : Fin 1 => (child v i).Index
      let f (k : (child v 0).Index) := ‖physicalT3PlaneVertexFactor g.value v *
        (child v 0).amplitude k‖ₑ
      change (∑ j, f (e j)) = _
      rw [e.sum_comp]
      simp only [f, enorm_mul, PhysicalT3PlaneRows.absMass, Finset.mul_sum]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      exact congrArg (@Finset.univ (child v 0).Index) (Subsingleton.elim _ _)]
    exact hrow v
  refine hFinite.trans ?_
  have hLayout (π : Equiv.Perm (Fin 0)) (h : H) :
      (∑ u : S, charge (⟨Fin.elim0,π,u,h⟩ : V)) ≤ C * B := by
    let P (u : S) := (y (⟨Fin.elim0,π,u,h⟩ : V) pin).2 = 0
    let e (u : {u : S // P u}) :
        {v : Fin (a.words 0).length → JetLeg × Pt // (v pin).2 = 0} :=
      ⟨y (⟨Fin.elim0,π,u.val,h⟩ : V), u.property⟩
    have he : Function.Injective e := by
      intro u u' hEq
      exact Subtype.ext (unaryVacuumChildWord_injective a π h
        (congrArg Subtype.val hEq))
    change (∑ u : S, if P u then C * mass (y (⟨Fin.elim0,π,u,h⟩ : V)) else 0) ≤ _
    rw [← Finset.sum_filter]
    calc
      _ = ∑ u : {u : S // P u}, C * mass (e u).val :=
        Finset.sum_subtype (p := P) _ (by simp)
          (fun u => C * mass (y (⟨Fin.elim0,π,u,h⟩ : V)))
      _ ≤ _ := ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul' le_rfl
    let : Fintype {u : S // P u} := inferInstance
    rw [← tsum_fintype (L := SummationFilter.unconditional {u : S // P u})]
    exact (ENNReal.tsum_comp_le_tsum_of_injective he (fun u => mass u.val)).trans hB
  simp only [V, PhysicalT3ProductionVertex, Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Finset.sum_comm]
  have ha : (default : Fin ([] : SourceWord).length → Fin 1) = Fin.elim0 := Subsingleton.elim _ _
  simpa only [Nat.factorial_zero, Nat.cast_one, one_mul, Fintype.sum_unique, ha] using
    uvPlaneCorrection_selfLayoutSum_le_of_historyMass a
      (fun π h => ∑ u : S, charge (⟨Fin.elim0,π,u,h⟩ : V)) (C*B) hLayout

/-- On the original one-child vacuum datum, the unpermuted first child
slot stays at the origin, and the Gram factor pays all contracted pairs. -/
theorem PhysicalT3PlaneShellCutoff.scalarDatumRows_unary_absMass_le_of_pinnedChild
    (F : PhysicalT3PlaneShellCutoff) {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {κ s Ci Cg Cp : ℝ} (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (d : SourceRGVacuumColorDatum 1) (R : PhysicalT3PlaneCoefficientRows) (B : ℝ≥0∞)
    (hB : ∀ (i : Fin (d.family.words 0).length), i.val = 0 →
      (∑' y : {u : Fin (d.family.words 0).length → JetLeg × Pt // (u i).2 = 0},
        ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val)) *
          (R [] _ (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)).absMass) ≤ B) :
    (F.scalarDatumRows g d R []).absMass ≤
      ENNReal.ofReal ((Cg*s)^(firstTreeRoleCount (jetKernelOneStepInputRole d.selection
          (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack) /
        ((d.family.words 0).length.factorial : ℝ)) * B := by
  let pin : Fin (d.family.words 0).length := ⟨0, by rw [d.length]; omega⟩
  exact unaryVacuumVertexRows_absMass_le_of_pinnedChild g G d.vacuum d.family (F.internal _)
    d.mask _ _ R pin rfl B (hB pin rfl)

end TiltedIsing.Impl.RG.Packet3
