-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedColorTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedReceiveTransport
import all TiltedIsing.Impl.Reference.GMT17NativeChartSampler
import TiltedIsing.Impl.Reference.GMT17NativeChartScaleIndependence
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingPretrim
import Mathlib.Tactic

/-! # The transported child at the next Taylor receiver -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Filter
open scoped BigOperators Topology ENNReal

private theorem foldedTaylorPhysicalMomenta_of_exact (D : AdaptedInfraredCutoffData)
    (E : InfraredShellData) {l n : ℕ} (hl : 1 ≤ l) (α : Fin n → Fin 4) (q : Fin n → Momentum)
    (hq : ∀ i, momentumNorm (q i) ≤ chartCellSamplingRadius E l)
    (hzero : (∑ i, infraredPhysicalMomenta chartCellFermi α q i) = 0)
    (hα : ∑ i, referenceFlavorCharge (α i) = 0) :
    SourceRGPhysicalMomenta D l α (foldedCellToPhysicalMomentum D ∘ q) := by
  refine ⟨fun i => ?_, (foldedTaylorPhysicalCarrier_of_exact D E hl α q hq hzero hα).2⟩
  let c := 3 * D.shell.dStar.val / Real.pi
  have hc : 0 < c := div_pos (mul_pos (by norm_num) D.shell.dStar.property) Real.pi_pos
  let p := -chartCellMomentum (q i)
  have hq' : momentumNorm p ≤ (2 * Real.pi / 3) / (2 : ℝ)^l := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt 2)
    rw [← chartCellMomentum_norm (q i), ← mul_div_assoc, ← chartCellSamplingRadius_eq_native E hl]
    exact hq i
  change momentumNorm (D.A (D.A.symm (c • p))) ≤ _
  rw [D.A.apply_symm_apply, referenceLattice_momentumNorm_smul hc]
  calc
    _ ≤ c * ((2 * Real.pi / 3) / 2^l) := mul_le_mul_of_nonneg_left hq' hc.le
    _ = 2 * infraredScale D.shell l := by
      unfold c infraredScale
      field_simp

private theorem foldedQuadraticLabels_of_neutral (α : Fin 2 → Fin 4)
    (hα : ∑ i, referenceFlavorCharge (α i) = 0) :
    ∃ (w : Fin 2) (π : Equiv.Perm (Fin 2)), α = jetQuadraticLabels w ∘ π := by
  have H : ∀ a b : Fin 4, (∑ i, referenceFlavorCharge (![a, b] i)) = 0 →
      ∃ (w : Fin 2) (π : Equiv.Perm (Fin 2)), ![a, b] = jetQuadraticLabels w ∘ π := by decide
  have ha : α = ![α 0, α 1] := by funext i; fin_cases i <;> rfl
  rw [ha] at hα ⊢
  exact H _ _ hα

/-- On the ordinary conserving carrier, the same outgoing normalization
and the two actual receiving preparations preserve the full signed
symbol relation. Degree two reduces to the diagonal by the original
exterior permutation. The four-leg case uses the inherited quartet with
its negative sign, and local subtraction vanishes in higher degrees. -/
theorem printedFixedRatioFolded_prepare_childTransport
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ b : ℝ}, 0 < κ → κ ≤ cap → 1 ≤ b →
      ∀ {κ' b' : ℝ}, 0 < κ' → 0 < b' →
      ∀ (j : ℕ), 1 ≤ j → ∀ (K : JetKernel chartCellFermi) (U : JetKernel D.shell.p),
        let s := infraredScale E j
        let l := j + 1
        let t := infraredScale D.shell l
        let _ : JetSamplingKernel := jetF54SamplingKernel D
        (wickJoinedReweight K κ s).pretrimNorm κ b s < ⊤ →
        U.FiniteAt κ' b' t → (U.trim D.shell l).FiniteAt κ' b' t →
        FoldedTaylorChildTransport D E l K U →
        ∀ (a : ℝ) (w z : ℕ → ℝ) (fresh line cut : ℕ), l < cut →
          FoldedTaylorChildTransport D E l
            ((printedFixedRatioFoldedProjectionCut E a w z false fresh line cut).prepare l K)
            (U.trim D.shell l) := by
  obtain ⟨cap₂, hc₂, H₂⟩ := printedFixedRatioFolded_prepare_quadratic_transport_of_symbols D E
  obtain ⟨cap₄, hc₄, H₄⟩ := printedFixedRatioFolded_prepare_quartic_transport_of_symbols D E
  obtain ⟨capH, hcH, HH⟩ := printedFixedRatioFolded_prepare_higher_transport_of_symbols D E
  refine ⟨min cap₂ (min cap₄ capH), lt_min hc₂ (lt_min hc₄ hcH), ?_⟩
  intro κ b hκ hcap hb κ' b' hκ' hb' j hj K U s l t sampling
  let _ : JetSamplingKernel := sampling
  intro hK hU htrim hinput a w z fresh line cut hcut n α q hq hzero hα
  let T := foldedCellToPhysicalMomentum D
  let B := (printedFixedRatioFoldedProjectionCut E a w z false fresh line cut).prepare l K
  let V := U.trim D.shell l
  change B.symbol n α q = foldedTaylorSymbolFactor D α q * V.symbol n α (T ∘ q)
  have hl : 1 ≤ l := Nat.succ_pos j
  have hp := foldedTaylorPhysicalMomenta_of_exact D E hl α q hq.1 hzero hα
  have h₂ := H₂ hκ (hcap.trans (min_le_left _ _)) hb hκ' hb' j hj K U hK hU htrim a w z fresh line cut hcut
  have h₄ := H₄ hκ (hcap.trans ((min_le_right _ _).trans (min_le_left _ _))) hb hκ' hb' j hj K U hK hU htrim
  have hH := HH hκ (hcap.trans ((min_le_right _ _).trans (min_le_right _ _))) hb hκ' hb' j hj K U hK hU htrim
  rcases n with _ | _ | _ | _ | n
  · have hz {f : Fin 2 → Momentum} (U : JetKernel f) (q : Fin 1 → Momentum) : U.symbol 0 α q = 0 :=
      U.symbol_eq_zero_of_not_supported 0 α q (fun h => by have := h.1; omega)
    rw [hz, hz, mul_zero]
  · obtain ⟨ω, π, hword⟩ := foldedQuadraticLabels_of_neutral α hα
    let q₀ := q ∘ π.symm
    have hq₀ : q = q₀ ∘ π := by funext i; simp [q₀]
    have hperm :
        (∑ i, infraredPhysicalMomenta chartCellFermi (jetQuadraticLabels ω) q₀ i) = 0 := by
      have hh := hzero
      rw [hword, hq₀] at hh
      change (∑ i, infraredPhysicalMomenta chartCellFermi (jetQuadraticLabels ω) q₀ (π i)) = 0 at hh
      rwa [Equiv.sum_comp π (infraredPhysicalMomenta chartCellFermi (jetQuadraticLabels ω) q₀)] at hh
    let p := q₀ 0
    have hqconst : q₀ = fun _ => p := x110QuadraticMomenta_eq ω q₀ hperm
    have hr : momentumNorm p ≤ chartCellSamplingRadius E l := hq.1 (π.symm 0)
    have hg : ∀ᶠ p : Momentum in 𝓝 0, momentumNorm p ≤ chartCellSamplingRadius E l := by
      have hc : Continuous momentumNorm := by fun_prop [momentumNorm]
      have h := hc.continuousAt.eventually_lt
        (g := fun _ : Momentum => chartCellSamplingRadius E l) continuousAt_const
        (by simpa [momentumNorm] using chartCellSamplingRadius_pos E l : momentumNorm 0 < _)
      exact h.mono fun _ h => h.le
    have hdiag (p : Momentum) (hp : momentumNorm p ≤ chartCellSamplingRadius E l) :
        K.symbol 1 (jetQuadraticLabels ω) (fun _ => p) =
          foldedTaylorSymbolFactor D (jetQuadraticLabels ω) (fun _ => p) *
            U.symbol 1 (jetQuadraticLabels ω) (fun _ => T p) :=
      hinput 1 _ _ (jetPhysicalCarrier_quadratic ω p hp) (x110Quadratic_balance chartCellFermi ω p)
        (x110Quadratic_charge ω)
    have hdiagG := hg.mono hdiag
    have hphys := foldedTaylorPhysicalMomenta_of_exact D E hl (jetQuadraticLabels ω) (fun _ => p)
      (fun _ => hr) (x110Quadratic_balance chartCellFermi ω p) (x110Quadratic_charge ω)
    have he := h₂ ω hdiagG p hr hphys (hdiag p hr)
    have hpermK := B.symbol_permute 1 _ (fun _ => p) (by
      rw [← jetPhysicalMomentum_sum]
      exact (jetPhysicalCarrier_quadratic ω p hr : JetPhysicalCarrier chartCellFermi _ _ _).2) π
    have hpermU := V.symbol_permute 1 _ (fun _ => T p) (by
      rw [← jetPhysicalMomentum_sum]
      exact hphys.2) π
    change B.symbol 1 _ _ = foldedTaylorSymbolFactor D (jetQuadraticLabels ω) (fun _ => p) * V.symbol 1 _ _ at he
    have hqEq : q = fun _ => p := hq₀.trans (congrArg (fun q : Fin 2 → Momentum => q ∘ π) hqconst)
    have hF : foldedTaylorSymbolFactor D α q =
        foldedTaylorSymbolFactor D (jetQuadraticLabels ω) (fun _ => p) := by
      rw [hword, hqEq]
      let J := |(foldedCellToPhysicalFrequency D).toLinearEquiv.toLinearMap.det|⁻¹
      let f (i : Fin 2) := foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D)
        (jetQuadraticLabels ω i) p
      change (J : ℂ) * (∏ i, f (π i)) = (J : ℂ) * ∏ i, f i
      rw [Equiv.prod_comp π f]
    rw [hF, hword, hqEq]
    change B.symbol 1 (jetQuadraticLabels ω ∘ π) ((fun _ => p) ∘ π) =
      foldedTaylorSymbolFactor D (jetQuadraticLabels ω) (fun _ => p) *
        V.symbol 1 (jetQuadraticLabels ω ∘ π) ((fun _ => T p) ∘ π)
    rw [hpermK, hpermU, he]
    ring
  · have hz {f : Fin 2 → Momentum} (U : JetKernel f) (q : Fin 3 → Momentum) : U.symbol 2 α q = 0 :=
      U.symbol_eq_zero_of_not_supported 2 α q (fun h => (by decide : ¬ Even 3) h.2.1)
    rw [hz, hz, mul_zero]
  · have hzero₄ : ∑ i, infraredPhysicalMomenta chartCellFermi id (0 : Fin 4 → Momentum) i = 0 := by
      rw [jetPhysicalMomentum_sum]
      change jetWordMomentum chartCellFermi jetQuarticWord + jetQuasiMomentum id 0 = 0
      rw [jetQuarticWord_momentum]
      simp [jetQuasiMomentum]
    have hcharge : ∑ i : Fin 4, referenceFlavorCharge (id i) = 0 := by
      ext f
      fin_cases f <;> decide
    have h₀ := hinput 3 id 0
      (jetPhysicalCarrier_quartic_zero chartCellFermi _ (chartCellSamplingRadius_pos E l).le) hzero₄ hcharge
    exact h₄ (by simpa only [foldedTaylorSymbolFactor, Function.comp_def, Pi.zero_def, map_zero] using h₀)
      a w z fresh line cut hcut α q hq hp (hinput 3 α q hq hzero hα)
  · exact hH a w z fresh line cut hcut (n + 3) (by omega) α q hq hp
      (hinput (n + 4) α q hq hzero hα)

end TiltedIsing.Impl.Reference.GMT17Printed
