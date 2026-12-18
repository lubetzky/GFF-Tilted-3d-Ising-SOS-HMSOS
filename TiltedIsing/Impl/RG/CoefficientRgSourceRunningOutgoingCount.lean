-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingColors
public import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import Mathlib.Tactic

/-! # Counted rows at fixed outgoing selection -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- An individual absolute Taylor channel at fixed source allocation.
The external pivot pins an actual retained occurrence. Its source
positions are summed independently of the fermion coordinates. -/
@[expose] noncomputable def sourceRGOutgoingColorRow
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (pin : Fin d.external) (owner : Fin m → Fin (r + 1)) (typ : Fin m → Fin 3)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i})
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (v : {z : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
      (z (sourceRetainedBlock d.pairs d.external pin)).2 = 0} × (Fin m → ℤ × ℤ)) : ℝ :=
  let s := infraredScale D.shell j
  let G := jetKernelOneStepCovariance (sourceRGPairing D g j).value
    (fun k => v.1.val (Fin.castAdd d.external k))
  let ext := fun k => v.1.val (sourceRetainedBlock d.pairs d.external k)
  let X := Set.range (fun k => rgIntegerDisplacement (ext k).2) ∪
    Set.range (fun k => rgIntegerDisplacement (v.2 k))
  let K (i : Fin (r + 1)) (α : Fin (d.family.words i).length → JetLeg)
      (x : Fin (d.family.words i).length → ℤ × ℤ) :=
    sourceRGMixedRunningChild D g H V w j (d.mask i) α x
      (fun k => (selectedPatchFourierCoord (v.2 (labels i k).val), typ (labels i k).val))
  (s ^ 2) ^ r * Real.exp (κ * Real.sqrt (s * Metric.diam X)) *
    (‖jetKernelOneStepDatumNormalization d.family * ((s : ℂ) ^ jetWordOrder (fun k => (ext k).1) *
      (jetKernelOneStepInputProduct d.family K v.1.val *
        renormalizedVertexBBFChannel d.family G h.1.val h.2.val))‖ / (d.external.factorial : ℝ))

private theorem rootedRow_tsum_cast
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {f f' m : ℕ} (he : f = f') (pivot : Fin f)
    (mask : (Fin f → JetLeg) → Prop) (typ : Fin m → Fin 3) :
    (∑' z, sourceRGMixedRunningRootedRow D g H V w j κ pivot mask typ z) =
      ∑' z, sourceRGMixedRunningRootedRow D g H V w j κ (Fin.cast he pivot)
        (fun α => mask (fun k => α (Fin.cast he k))) typ z := by
  subst f'
  simp

/-- Sum the actual compatible histories of one canonical color datum.
Only the capacity of the contracted complement enters the count. The
bound keeps each exact color mass for the next sum over valid masks. -/
theorem sourceRGOutgoingColorRow_histories_le_of_sampledBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGPairing D g j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D g j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (B : ℕ → ℕ → ℝ)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (pin : Fin d.external)
    (owner : Fin m → Fin (r + 1)) (typ : Fin m → Fin 3)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i}) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningMarkedChildMassBoundThrough D g H V w j κ B m →
    let row := sourceRGOutgoingColorRow D g H V w j κ d pin owner typ count labels
    let mass (i : Fin (r + 1)) := (∑' z, sourceRGMixedRunningRootedRow D g H V w j κ
      (0 : Fin (d.degree i + 2)) (jetKernelOneStepWordColorMask (d.color i))
      (fun k => typ (labels i k).val) z) / ((d.degree i + 2).factorial : ℝ)
    (∀ h, Summable (row h)) ∧
      (∑ h, ∑' v, row h v) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun i => d.degree i + 2 - d.retained i)) : ℝ) *
        ((Cgram * s) ^ (d.pairs - r) * (Cint * s) ^ r * ∏ i, mass i) := by
  classical
  intro s w hAnalytic hMarked row mass
  obtain ⟨root, pivot, hpivot⟩ := d.retained_pivot_exists pin
  have hp : (d.family.words root).get (pivot root) = sourceRetainedBlock d.pairs d.external pin :=
    hpivot
  let Hist := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  let srcType (i : Fin (r + 1)) (k : Fin (count i)) := typ (labels i k).val
  let child (i : Fin (r + 1)) :=
    sourceRGMixedRunningRootedRow D g H V w j κ (pivot i) (d.mask i) (srcType i)
  have hChild (i : Fin (r + 1)) : Summable (child i) :=
    (sourceRGMixedRunningChild_mass_le_of_sampledBudgetAtOrder D g H V w j G.kappa_nonneg hρ hU
      B _ (d.degree i) (count i) (hMarked _ (by
        simpa only [← Fintype.card_congr (labels i), Fintype.card_fin] using sourceRGAllocation_count_le owner i) _) (d.length i) (pivot i) (d.mask i) (srcType i)).1
  have hMass (i : Fin (r + 1)) :
      (∑' z, child i z) / ((d.family.words i).length.factorial : ℝ) = mass i := by
    have hc := rootedRow_tsum_cast D g H V w j κ (d.length i) (pivot i) (d.mask i) (srcType i)
    have hm : (fun α => d.mask i (fun k => α (Fin.cast (d.length i) k))) =
        jetKernelOneStepWordColorMask (d.color i) :=
      funext fun α => propext (d.mask_original i α)
    rw [hm] at hc
    dsimp only [child, mass, srcType]
    rw [hc]
    rw [show ((d.family.words i).length.factorial : ℝ) = ((d.degree i + 2).factorial : ℝ) from
      congrArg (fun n : ℕ => (n.factorial : ℝ)) (d.length i)]
    exact congrArg (fun t : ℝ => t / ((d.degree i + 2).factorial : ℝ))
      (sourceRGMixedRunningRootedRow_tsum_pivot_of_analytic Q Kf L M sites y D g H V j κ
        (Fin.cast (d.length i) (pivot i)) 0 (jetKernelOneStepWordColorMask (d.color i))
        (srcType i) (fun E α x => hAnalytic E _ α x))
  let K := (Cgram * s) ^ (d.pairs - r) * (Cint * s) ^ r * ∏ i, mass i
  have hrow (h : Hist) : Summable (row h) ∧ (∑' v, row h v) ≤ K := by
    have ht : h.1.val.toList.length = r := by
      have hc := wickSpanningTrees_card h.1.property
      rw [Fintype.card_fin] at hc
      rw [Finset.length_toList]
      omega
    have he := sourceRGRunningOutgoingChannel_sum_le_of_rootedRows Q Kf L M sites y D g H V j
      G hpoint d.family d.mask h root pivot owner typ count labels hAnalytic hChild
    let E : {z : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
        (z ((d.family.words root).get (pivot root))).2 = 0} × (Fin m → ℤ × ℤ) ≃
        {z : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
          (z (sourceRetainedBlock d.pairs d.external pin)).2 = 0} × (Fin m → ℤ × ℤ) :=
      Equiv.prodCongr (Equiv.subtypeEquivRight fun z => by rw [hp]) (Equiv.refl _)
    change Summable (row h ∘ E) ∧ (∑' v, (row h ∘ E) v) ≤
      (Cgram * s) ^ (d.pairs - h.1.val.toList.length) *
        (∏ _ : {i : Fin (r + 1) // i ≠ root}, Cint * s) *
          ∏ i, (∑' z, child i z) / ((d.family.words i).length.factorial : ℝ) at he
    have hSum : (∑' v, (row h ∘ E) v) = ∑' v, row h v := E.tsum_eq _
    rw [E.summable_iff, hSum] at he
    simpa only [ht, hMass, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin, Nat.add_sub_cancel, K] using he
  have hK : 0 ≤ K := by
    dsimp only [K]
    apply mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg G.gram_pos.le G.scale_pos.le) _)
      (pow_nonneg (mul_nonneg G.line_pos.le G.scale_pos.le) _))
    apply Finset.prod_nonneg
    intro i _
    exact div_nonneg (tsum_nonneg fun z => by
      dsimp only [sourceRGMixedRunningRootedRow]
      positivity) (by positivity)
  refine ⟨fun h => (hrow h).1, ?_⟩
  apply (Finset.sum_le_sum fun h _ => (hrow h).2).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hK
  have hc := jetKernelOneStep_wick_histories_card_le d.family.blackVertex d.family.whiteVertex
  have he : (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
      Sum.elim d.family.blackVertex d.family.whiteVertex j = v}) =
      (fun i => d.degree i + 2 - d.retained i) := funext d.capacity
  have hTree := congrArg (fun c : Fin (r + 1) → ℕ =>
    Nat.card (JetKernelOneStepAssignedWickTrees c)) he
  have hCount : Fintype.card Hist ≤
      Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d.degree i + 2 - d.retained i)) :=
    (Nat.card_eq_fintype_card (α := Hist)).symm.trans_le (hc.trans_eq hTree)
  exact_mod_cast hCount

end TiltedIsing.Impl.RG

end
