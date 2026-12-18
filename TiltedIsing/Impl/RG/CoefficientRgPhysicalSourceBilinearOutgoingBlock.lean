-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingEngineering
import Mathlib.Tactic

/-! # The retained-sector block of the physical bilinear remainder -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The outgoing remainder weight applied to a representative in a
single even field sector. -/
@[expose] noncomputable def sourceRGBilinearOutgoingTerm
    {m : ℕ} (raw : (Fin m → JetLeg) → (Fin m → ℤ × ℤ) → ℂ)
    (ζ : ℂ) (κ ρ s : ℝ) (k : ℕ)
    (u : (Fin (2 * k + 2) → JetLeg) × (Fin (2 * k + 2) → ℤ × ℤ)) : ℝ :=
  sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) ⟨k, u⟩ *
    ‖sourceRGRawNormalize ζ (sourceRGRawSector raw) (2 * k + 2) u.1 u.2‖

/-- A signed representative of a bilinear contraction agrees on all
adapted low tests. The signed output includes the connected expansion's
arity factorial. -/
@[expose] def SourceRGBilinearOutgoingRepresents
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    (g : JetKernelOneStepPairingData D.shell.p)
    {r : ℕ} (z : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (z.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (raw : (Fin z.external → JetLeg) → (Fin z.external → ℤ × ℤ) → ℂ) : Prop :=
  let F := jetKernelOneStepAlternatingContraction z.family g.value
    (Function.update (sourceRGRawMaskedInput z.family z.mask U) root
      (sourceRGRawPhysicalBilinearWord z root order U))
  ∀ {Rφ : ℝ} (φ : JetLowFamily Rφ z.external), Rφ ≤ Real.pi →
    ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi →
    (∀ i α, ∀ᵐ p ∂(φ i α).spectralMeasure, p ∈ jetAdaptedLowRegion D j) →
    (((r + 1).factorial : ℂ)⁻¹ *
      (∑ α : Fin z.external → JetLeg, ∑' x, F α x * ∏ i, φ.jetValue i (α i) (x i)) =
      ∑ α : Fin z.external → JetLeg, ∑' x, raw α x * ∏ i, φ.jetValue i (α i) (x i)) ∧
    ∀ α, Summable (fun x => raw α x * ∏ i, φ.jetValue i (α i) (x i))

set_option backward.isDefEq.respectTransparency false in
/-- On the actual causal shell, the full block of positive even retained
degrees at fixed complete degrees fits a single counted branching
majorant. The bound is on the same representatives that give the signed
physical pairings (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem matchedBulkFlow_physicalBilinear_outgoingBlock_of_causal
    (D : AdaptedInfraredCutoffData) (hcut : (D.shell.dStar : ℝ) ≤ 1) :
    ∃ ε κ cΓ lam L Cmoment : ℝ,
      0 < ε ∧ 0 < κ ∧ 0 < cΓ ∧ 0 < lam ∧ 0 < L ∧ 0 < Cmoment ∧
    ∀ {κFlow ρFlow K : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ ε →
    ∀ (j : ℕ) {b ρin ρout : ℝ}, 0 < b → b ≤ 1 → 0 < ρin → 0 ≤ ρout →
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    ∀ {r : ℕ} (_hr : 0 < r) (d : Fin (r + 1) → ℕ) (root : Fin (r + 1))
    (hd : d root = 0) (E : Finset (Fin (r + 1) → ℕ))
    (k q : (Fin (r + 1) → ℕ) → ℕ),
    (∀ e ∈ E, (∀ i, e i ≤ d i + 2) ∧ (∑ i, e i) = 2 * k e + 2 ∧
      (∑ i, (d i + 2)) = 2 * q e + (2 * k e + 2) ∧ r ≤ q e) →
    ∀ (pivot : (i : Fin (r + 1)) → Fin (d i + 2)) (U : Fin (r + 1) → SourceRGRawKernel),
    (∀ i, i ≠ root → ∀ α x t,
      ‖U i (d i + 2) α (fun f => x f + t)‖ = ‖U i (d i + 2) α x‖) →
    let mass i := sourceRGChildMassTerm (i = root) (pivot i) κ s b (U i)
    (∀ i, Summable (mass i)) →
    let Sel (e : E) := JetKernelOneStepSelections (fun i => d i + 2) e.val
    let datum (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e.val S c
    let order (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :
        Fin 2 ≃ Fin ((datum e S c).family.words root).length :=
      finCongr ((by rw [hd, zero_add] : d root + 2 = 2).symm.trans
        ((datum e S c).length root).symm)
    ∃ raw : (e : E) → (S : Sel e) → (c : JetKernelOneStepColorFiber d e.val S) →
        (Fin (datum e S c).external → JetLeg) → (Fin (datum e S c).external → ℤ × ℤ) → ℂ,
      (∀ e S c, SourceRGBilinearOutgoingRepresents D j g (datum e S c) root
        (order e S c) U (raw e S c)) ∧
      let W (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :=
        sourceRGBilinearOutgoingTerm (raw e S c) ζ κ ρout s (k e)
      (∀ e S c, Summable (W e S c)) ∧
      (∑ e : E, ∑ S : Sel e, ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' u, W e S c u) ≤
        (Cmoment * (s / 2)) * ((4 * L + 2) * (2 / b ^ 2)) *
          (jetKernelOneStepCountedBranching (fun i => d i + 2)
            ((ρout / ρin) * Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρin) lam *
            ∏ i, ((ρin * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) *
              ∑' u, mass i u) := by
  obtain ⟨ε, κ, c₁, cΓ, C, L, Cmoment, hε, hκ, h₁, hΓ, hC, hL, hmoment, hstep⟩ :=
    matchedBulkFlow_physicalBilinear_outgoingDegree_of_causal D hcut
  let lam := max C c₁ / cΓ
  have hlam : 0 < lam := div_pos (h₁.trans_le (le_max_right _ _)) hΓ
  refine ⟨ε, κ, cΓ, lam, L, Cmoment, hε, hκ, hΓ, hlam, hL, hmoment, ?_⟩
  intro κFlow ρFlow K O hflow hnorm hsmall j b ρin ρout hb hb₁ hρin hρout s ζ g
    r hr d root hd E k q hE pivot U hU mass hmass Sel datum order
  choose raw hOut hTest using fun (e : E) =>
    hstep O hflow hnorm hsmall j hb hb₁ hρout hr d e.val root hd (k e) (hE e e.property).2.1
      pivot U hU hmass
  refine ⟨raw, fun e S c => hTest e S c, ?_⟩
  intro W
  let M i := ∑' u, mass i u
  have hM i : 0 ≤ M i := by
    apply tsum_nonneg
    intro u
    dsimp only [mass, sourceRGChildMassTerm, jetPositionWeight]
    split_ifs <;> positivity
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let B (e : Fin (r + 1) → ℕ) :=
    (Cmoment * (s / 2)) *
      (4 * (ρout * Real.sqrt (s / 2)) ^ (2 * k e + 2) * ‖ζ⁻¹‖ ^ (k e + 1)) *
      ((r + 1).factorial : ℝ)⁻¹ *
      ((∏ i, ((d i + 2).choose (e i) : ℝ)) *
        sourceRGBilinearOutgoingSelectionFactor d e s L c₁ cΓ C b * ∏ i, M i)
  have hout (e : E) := hOut e (fun _ _ _ => 0) (by simp)
  have hn (e : Fin (r + 1) → ℕ) : (2 * k e + 2) / 2 = k e + 1 := by omega
  have hbound (e : E) :
      (∑ S : Sel e, ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' u, W e S c u) ≤ B e := by
    simpa only [W, B, M, sourceRGBilinearOutgoingTerm, sub_zero, hn] using (hout e).2
  refine ⟨fun e S c => ?_, ?_⟩
  · unfold W sourceRGBilinearOutgoingTerm
    simpa only [sub_zero] using (hout e).1 S c
  calc
    _ ≤ ∑ e : E, B e := Finset.sum_le_sum fun e _ => hbound e
    _ = ∑ e ∈ E, B e :=
      (Finset.sum_subtype E (fun _ => Iff.rfl) B).symm
    _ ≤ _ := by
      have hE' (e) (he : e ∈ E) : (∀ i, e i ≤ d i + 2) ∧
          (∑ i, e i) = 2 * (k e + 1) ∧
          (∑ i, (d i + 2)) = 2 * q e + 2 * (k e + 1) ∧ r ≤ q e := by
        obtain ⟨hle, hret, hdeg, hq⟩ := hE e he
        exact ⟨hle, by omega, by omega, hq⟩
      simpa only [B, lam, Nat.mul_add, Nat.mul_one] using
        sourceRGBilinearOutgoing_selectionSum_le d E (fun e => k e + 1) q hE'
          M hM ζ hρin hρout hs hL.le hΓ h₁.le hmoment.le

end TiltedIsing.Impl.RG
