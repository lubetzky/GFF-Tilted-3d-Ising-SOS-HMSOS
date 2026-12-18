-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedPlaquetteRaw
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedFastLine
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChartDeterminant
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquettePhysicalPair
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # Signed physical placement of the inherited plaquette pair -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped InnerProductSpace

private theorem innerPair_pointwiseBound (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ ≤ 1 / 2) :
    ∃ T : ℝ, ∀ x y, ‖((chartTwoStartUnitCandidate D).pair h).value x y‖ ≤ T ^ 2 := by
  obtain ⟨c₁, cΓ, cap, _, _, hcap, H⟩ := chartTwoStartUnit_sineBranchShellControl D
  obtain ⟨S⟩ := H (κ := 0) le_rfl hcap.le hj h hz
  let ζ : ℂ := 1 + KernelChart.z h
  have hζ : ζ ≠ 0 := GMT17NativeShell.one_add_ne_zero_of_small hz
  have hζ₂ : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) (KernelChart.z h)
    rw [norm_one] at hh
    change ‖ζ‖ ≤ 2
    linarith
  have ht := rescalePairing_shellControl S.shell ζ 2 (by norm_num) hζ₂
  rw [(chartTwoStartUnitCandidate D).rescale_oldUnitPair h hζ] at ht
  simp only [zero_mul] at ht
  let G : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair h)
      0 (infraredScale D j) (2 * c₁) (2 * cΓ) := ht
  letI := G.normedGroup
  letI := G.innerSpace
  let A (l : JetLeg) := Real.sqrt (2 * cΓ * infraredScale D j) *
    infraredScale D j ^ l.2.order
  have hA (l : JetLeg) : 0 ≤ A l :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg G.scale_pos.le _)
  let T := ∑ l, A l
  have hT (l : JetLeg) : A l ≤ T :=
    Finset.single_le_sum (f := A) (fun l _ => hA l) (Finset.mem_univ l)
  refine ⟨T, fun x y => ?_⟩
  rw [G.gram, sq]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul ((G.left_bound x).trans (hT x.1)) ((G.right_bound y).trans (hT y.1))
      (norm_nonneg _) ((hA x.1).trans (hT x.1)))

/-- Move the raw finite one-pair contraction to the physical plaquette
sites. The two retained slots keep their signed order and the fast
pair uses the printed dressed line at the producing shell. -/
theorem printedPreparedBare_inner_onePair_physical (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (h : Hist j) (z : ℝ) (hr : KernelChart.z h = (z : ℂ))
    (hz : ‖KernelChart.z h‖ ≤ 1 / 2) (a : ℝ) (q : Probe (j + 1) 2) :
    let g := (chartTwoStartUnitCandidate D).pair h
    let y (σ : Equiv.Perm (Fin 4)) (t : Position) (i : Fin 4) := t + plaquetteOffset (σ i)
    let C (i : Fin 2) (u : Position) :=
      chartConstantSiteVector u (q.color i) *
        packetAt (q.packet i) (u - chartCellSite (q.color i) 0)
    let F (σ : Equiv.Perm (Fin 4)) (t : Position) :=
      (Equiv.Perm.sign σ : ℂ) *
        (if chartSiteParity (y σ t 0) = 0 ∧ chartSiteParity (y σ t 1) = 1 then
          planeFieldCovariance (dressedLine j z) (bareFieldAt (y σ t 0)) (bareFieldAt (y σ t 1))
        else 0) * (C 0 (y σ t 2) * C 1 (y σ t 3))
    (∀ σ, Summable (F σ)) ∧
      (∑ i : PrintedPreparedPlaquetteOnePair,
        (JetKernel.oneStepCanonicalSelf g i.val (printedPreparedBareTerm a .plaquette)).lowForm
          0 (preparedParentCellProbe D q)) =
        (BareEndpoint.plaquette.activity a / 2) * ∑' t : Position, ∑ σ, F σ t := by
  intro g y C F
  let B := printedPreparedBareTerm a .plaquette
  let φ := preparedParentCellProbe D q
  let U (v : Fin 4 → JetLeg × Position) :=
    if (v 0).1.1.val % 2 = 0 ∧ (v 1).1.1.val % 2 ≠ 0 then
      B.value 4 (fun i => (v i).1) (fun i => (v i).2) * g.value (v 0) (v 1) *
        (φ.jetValue 0 (v 2).1 (v 2).2 * φ.jetValue 1 (v 3).1 (v 3).2)
    else 0
  have hraw := printedPreparedBare_inner_onePair_raw_sum D hj h hz a q
  have hbox : Summable U := hraw.1 1
  have horder := signed_onePair_retained_sum B g.value φ
  have hsum : (∑ i : PrintedPreparedPlaquetteOnePair,
      (JetKernel.oneStepCanonicalSelf g i.val B).lowForm 0 φ) =
      (1 / 4 : ℂ) * (2 * ∑' v, U v) :=
    hraw.2.trans (congrArg ((1 / 4 : ℂ) * ·) horder)
  let f (α β : Fin 4) (σ : Equiv.Perm (Fin 4)) (t : Position) :=
    (Equiv.Perm.sign σ : ℂ) * (chartConstantSiteVector (y σ t 0) α *
      chartConstantSiteVector (y σ t 1) β *
      g.value (chartZeroJetSite α (chartSiteCell (y σ t 0)))
        (chartZeroJetSite β (chartSiteCell (y σ t 1))) *
      (C 0 (y σ t 2) * C 1 (y σ t 3)))
  obtain ⟨T, hT⟩ := innerPair_pointwiseBound D hj h hz
  have hf (α β : Fin 4) (σ : Equiv.Perm (Fin 4)) : Summable (f α β σ) :=
    (placedPair_summable_of_bound g.value T hT q α β σ).mul_left (Equiv.Perm.sign σ : ℂ)
  have hb (p r : Fin 4) (x u : Position)
      (hp : ¬(p.val % 2 = 0 ∧ r.val % 2 ≠ 0)) :
      g.value (chartZeroJetSite p x) (chartZeroJetSite r u) = 0 :=
    chartPoint_pairing_zero_of_not_black_white D h (p, x) (r, u)
      (fun hc => hp ⟨hc.1, by simpa only [hc.2] using (by decide : (1 : ℕ) ≠ 0)⟩)
  have hlabel := printedPreparedBare_onePair_fastLabels_of_summable D a q g.value hb hbox
  change (∑' v, U v) = _ at hlabel
  have hz' : ‖(z : ℂ)‖ < 1 := hr ▸ hz.trans_lt (by norm_num)
  have hp (t : Position) (σ : Equiv.Perm (Fin 4)) :
      (∑ α : Fin 4, ∑ β : Fin 4, f α β σ t) = F σ t := by
    have hline := printedPreparedBare_directedFastLine_eq D h z hr hz' (y σ t 0) (y σ t 1)
    change (∑ α : Fin 4, ∑ β : Fin 4,
      chartConstantSiteVector (y σ t 0) α * chartConstantSiteVector (y σ t 1) β *
        g.value (chartZeroJetSite α (chartSiteCell (y σ t 0)))
          (chartZeroJetSite β (chartSiteCell (y σ t 1)))) = _ at hline
    dsimp only [f, F]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hline]
    ring
  refine ⟨fun σ => ?_, ?_⟩
  · exact (summable_sum fun α _ => summable_sum fun β _ => hf α β σ).congr
      (fun t => hp t σ)
  · refine hsum.trans ?_
    rw [hlabel]
    simp_rw [printedPreparedBarePlaquette_pair_tsum_eq_of_bound D (by omega) a q _ _ g.value
      (T ^ 2) (fun x u => hT _ _), ← tsum_mul_left]
    change (1 / 4 : ℂ) *
      (2 * ∑ α : Fin 4, ∑ β : Fin 4, BareEndpoint.plaquette.activity a *
        ∑ σ, ∑' t, f α β σ t) = _
    simp only [← Finset.mul_sum]
    have hmove (α β : Fin 4) :
        (∑ σ, ∑' t, f α β σ t) = ∑' t, ∑ σ, f α β σ t :=
      (Summable.tsum_finsetSum (fun σ _ => hf α β σ)).symm
    simp only [hmove]
    rw [sum_pair_tsum f hf]
    simp only [hp, tsum_mul_left]
    ring

end TiltedIsing.Impl.Reference.GMT17Printed
