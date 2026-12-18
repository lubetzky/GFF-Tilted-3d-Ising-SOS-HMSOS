-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarSuccessor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarWordMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarPointTransport
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarWordSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarBulkFast
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarStep

/-! # Signed reassembly of the positive planar connected orders -/

public section

namespace TiltedIsing.Impl.RG

/-- The pinned budgets justify every nonempty allocation of the centered
colour expansion. Its empty-allocation input is the ordinary bulk fast row. -/
theorem JetKernelOneStepColorDatum.rawCentered_eq_allocations_of_pinned_norm
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (e : Fin m → ℤ × ℤ) (hm : 0 < m)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g)
    (V : JetKernel D.shell.p) (S : SourceRGRawKernel)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    let s := infraredScale D.shell k
    let G := finiteVolumeBBFLiftedUnitPairing D (finiteVolumeBBFFlavorTwist D.shell.p θ) g s cg
    let C := sourceRGShellPairing D g
    V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e (fun f => S (f + 2)) 2 (κ + c) ρ s < ⊤ →
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    (∀ a y, Summable (fun z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ) =>
      jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask
        (fun _ => V.value)) (jetKernelOneStepOccurrences z a y) *
        renormalizedVertexCumulant d.family (jetKernelOneStepCovariance C.value z))) →
    sourceRGRawColorContraction C (r + 1) d (fun _ => sourceRGRawAdd V.value S) n α x -
      sourceRGRawColorContraction C (r + 1) d (fun _ => V.value) n α x =
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        sourceRGRawColorContraction C (r + 1) d (fun i => if a i then S else V.value) n α x := by
  classical
  intro s G C hV hS hPoint hBulk
  apply sourceRGRawColorContraction_centered_eq_allocations_of_summable C d V.value S n α x
  intro a π η y
  by_cases ha : a = fun _ => false
  · subst a
    exact hBulk (η ∘ π) (y ∘ π)
  · have hex : ∃ i, a i = true := by
      by_contra! he
      apply ha
      funext i
      cases hi : a i
      · rfl
      · exact (he i hi).elim
    obtain ⟨root, hr⟩ := hex
    have hF := d.planarAllocation_fibres_summable_of_pinned_norm Γ e hm D k g θ hθ
      κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg V S a root hr hV hS hPoint
    have hB : (fun i : Fin (r + 1) => if (if a i then m else 0) = 0 then V.value else S) =
        fun i => if a i then S else V.value := by
      funext i
      cases hi : a i <;> simp [hi, hm.ne']
    dsimp only at hF
    simp only [fun i => congrFun hB i] at hF
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    exact (d.rawFastRows_summable_of_liftFibres Γ (fun i => if a i then S else V.value)
      D (finiteVolumeBBFFlavorTwist D.shell.p θ) g ρ s cg hρ hs hcg hF
      (η ∘ π) (y ∘ π)).of_norm

/-- At a fixed planar word, absolute summability of the centered allocations
and of the bulk colour series identifies the signed allocation sum with
the difference of the two literal positive connected orders. -/
theorem sourcedPlanarBranch_eq_allocationSum_of_summable
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p) (r n : ℕ)
    (B S : SourceRGRawKernel) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (z : ℂ) :
    let A := Finset.univ.erase (fun _ : Fin (r + 2) => false)
    let row (d : JetKernelOneStepColorDatum (r + 2)) (a : Fin (r + 2) → Bool) :=
      sourceRGRawColorContraction G (r + 2) d (fun i => if a i then S else B) n α x
    let bulk (d : JetKernelOneStepColorDatum (r + 2)) :=
      sourceRGRawColorContraction G (r + 2) d (fun _ => B) n α x
    let full (d : JetKernelOneStepColorDatum (r + 2)) :=
      sourceRGRawColorContraction G (r + 2) d (fun _ => sourceRGRawAdd B S) n α x
    Summable bulk →
    Summable (fun d => ∑ a ∈ A, row d a) →
    (∀ d, full d - bulk d = ∑ a ∈ A, row d a) →
    z * (Transfer.hmsosSampledShell_planarRawOrder G (sourceRGRawAdd B S) (r + 1) n α x -
        Transfer.hmsosSampledShell_planarRawOrder G B (r + 1) n α x) =
      ∑' d, ∑ a ∈ A, (z * ((r + 2).factorial : ℂ)⁻¹) * row d a := by
  intro A row bulk full hBulk hRow hDiff
  have hFull : Summable full :=
    (hRow.add hBulk).congr (fun d => by rw [← hDiff, sub_add_cancel])
  simp only [Transfer.hmsosSampledShell_planarRawOrder]
  change z * ((∑' d, ((r + 2).factorial : ℂ)⁻¹ * full d) -
    ∑' d, ((r + 2).factorial : ℂ)⁻¹ * bulk d) = _
  rw [← (hFull.mul_left _).tsum_sub (hBulk.mul_left _), ← tsum_mul_left]
  apply tsum_congr
  intro d
  rw [← mul_sub, hDiff, ← Finset.mul_sum, mul_assoc]

/-- Joint retained-lift and positive-order convergence on the two literal
planar inputs, using the pinned source budgets and the ordinary bulk Wick budget. -/
theorem sourcedPlanarWord_positiveOrder_summable_of_pinned_norm_and_ordinaryWickBudget
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {n m : ℕ}
    (e : Fin m → ℤ × ℤ) (hm : 0 < m)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ) (hζ : ζ ≠ 0)
    (V : JetKernel D.shell.p) (S : SourceRGRawKernel)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ)
    {E : Finset CoefficientRgEdge} (input : CoefficientRgFiniteSource E → SourceRGRawKernel)
    (h₀ : input 0 = V.value) (R : NNReal) :
    let s := infraredScale D.shell k
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let C := sourceRGShellPairing D g
    V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e (fun f => S (f + 2)) 2 (κ + c) ρ s < ⊤ →
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 →
    (c₁ / cg) * (V.normAt (κ + c) ρ s).toReal +
      (s ^ 2 * P) * (planarSourcedJetRowNorm e (fun f => S (f + 2)) 2 (κ + c) ρ s).toReal ≤ 1 →
    SourceRGOrdinaryWickWordBudget C input ρ s ζ R →
    Summable (fun p : Transfer.HmsosSampledShellPositionLifts Γ x × ℕ =>
      ‖(ζ⁻¹ ^ ((n + 2) / 2) * (∏ j, χ (α j) (p.1.val j))) *
        (Transfer.hmsosSampledShell_planarRawOrder C (sourceRGRawAdd V.value S)
          (p.2 + 1) (n + 2) α p.1.val -
          Transfer.hmsosSampledShell_planarRawOrder C V.value (p.2 + 1) (n + 2) α p.1.val)‖) := by
  classical
  intro s τ χ G C hV hS hPoint hReserve hSmall hWick
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let Y := Transfer.HmsosSampledShellPositionLifts Γ x
  let z (v : Y) := ζ⁻¹ ^ ((n + 2) / 2) * (∏ j, χ (α j) (v.val j))
  let cfac (r : ℕ) := ((r + 1).factorial : ℂ)⁻¹
  let A (r : ℕ) := Finset.univ.erase (fun _ : Fin (r + 1) => false)
  let row (r : ℕ) (v : Y) (d : JetKernelOneStepColorDatum (r + 1)) (a : Fin (r + 1) → Bool) :=
    sourceRGRawColorContraction C (r + 1) d (fun i => if a i then S else V.value) (n + 2) α v.val
  let scaled (r : ℕ) (v : Y) (d : JetKernelOneStepColorDatum (r + 1)) :=
    ∑ a ∈ A r, (cfac r * ζ⁻¹ ^ ((n + 2) / 2)) *
      ((∏ j, χ (α j) (v.val j)) * row r v d a)
  have hsum : (∀ r, Summable (fun p : Y × JetKernelOneStepColorDatum (r + 1) =>
      ‖scaled r p.1 p.2‖)) ∧
      Summable (fun p : Y × ℕ => ‖∑' d, scaled p.2 p.1 d‖) :=
    sourcedPlanarWord_order_summable_of_pinned_norm Γ e hm D k g θ hθ κ c ρ cg c₁ cΓ P
      hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V S α x hV hS hPoint hReserve hSmall
  have hχ (l : JetLeg) (y : ℤ × ℤ) : χ l y ≠ 0 := by
    dsimp only [χ]
    split_ifs <;> exact (AddChar.val_isUnit _ _).ne_zero
  have hScale (r : ℕ) (v : Y) (d : JetKernelOneStepColorDatum (r + 1)) :
      scaled r v d = (z v * cfac r) * ∑ a ∈ A r, row r v d a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only [z]; ring
  have hRows (r : ℕ) (v : Y) : Summable (fun d => ∑ a ∈ A r, row r v d a) := by
    have hz : z v ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero hζ))
      (Finset.prod_ne_zero_iff.mpr (fun _ _ => hχ _ _))
    have hfac : cfac r ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have h := ((hsum.1 r).prod_factor v).of_norm
    change Summable (scaled r v) at h
    rw [show scaled r v = _ from funext (hScale r v)] at h
    exact (summable_mul_left_iff (mul_ne_zero hz hfac)).mp h
  let step (p : Y × ℕ) := (p.1, p.2 + 1)
  have hstep : Function.Injective step := by
    intro u v h
    change (u.1, u.2 + 1) = (v.1, v.2 + 1) at h
    injection h with hFst hSnd
    exact Prod.ext hFst (Nat.succ.inj hSnd)
  refine (hsum.2.comp_injective hstep).congr fun p => congrArg norm ?_
  have hBulk := hWick.rawBranchColours_summable C input hρ hs hζ R (n + 2) α p.1.val p.2
  rw [h₀] at hBulk
  have hEq := sourcedPlanarBranch_eq_allocationSum_of_summable C p.2 (n + 2) V.value S
    α p.1.val (z p.1) hBulk (hRows (p.2 + 1) p.1) (fun d =>
      d.rawCentered_eq_allocations_of_pinned_norm Γ e hm D k g θ hθ κ c ρ cg c₁ cΓ P
        hκ hc hρ hcg hc₁ hcost hP hg V S (n + 2) α p.1.val hV hS hPoint
        (fun a y => by
          have h := hWick.rawFastRow_summable C input d a y
          rwa [h₀] at h))
  change (∑' d, scaled (p.2 + 1) p.1 d) = _
  rw [hEq]
  exact tsum_congr fun d => (hScale (p.2 + 1) p.1 d).trans (Finset.mul_sum ..)

end TiltedIsing.Impl.RG
