-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedShell
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedProduct

import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation

/-! # Exact mixed-lift identity for the selected BBF children -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The physical mixed-lift score identity at the actual colour-selected
children. The phased quotient input is the original bulk periodization
on source-free slots and the absolute sourced periodization elsewhere. -/
theorem JetKernelOneStepColorDatum.mixedDatum_sub_periodized_eq_scoreSum_of_mass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (D : AdaptedInfraredCutoffData)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (k : ℕ) (κ ρ c₁ cΓ cGram : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (g : Fin 2 → ℝ × ℝ → ℂ) (hm : jetWickAdaptedRadius D k < Real.pi)
    (hg : SourceRGShellBounds D k κ c₁ cΓ g) (hcost : cΓ ≤ cGram)
    (V : Fin (r + 1) → JetKernel D.shell.p)
    (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (F : Fin (r + 1) → PlanarSourcedJetRows) (v : Fin (r + 1) → SourcedJetChart Γ)
    (root : Fin (r + 1)) (hroot : m root ≠ 0)
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (heven : ∀ i, Even (d.family.words i).length)
    (α : Fin d.external → JetLeg) (x : Fin d.external → Q[Γ]) :
    let s := infraredScale D.shell k
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    ∀ (hV : ∀ i, (V i).FiniteAt κ ρ s) (hphase : ∀ n a j γ, ‖phase n a j γ‖ = 1),
    (∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 κ ρ s < ⊤) →
    (∀ i, m i ≠ 0 → sourcedJetChartDecode Γ (fun j => (e i j : Q[Γ])) 2 κ ρ s (v i) = fun n a x =>
      (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
        planarSourcedPeriodization Γ
          (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype) (F i) n a x) →
    let U := fun i => (V i).periodizedChart Γ phase hphase κ ρ s hκ hρ hs (hV i)
    let child i := if m i = 0 then SourcedBBFChild.bulk (U i)
      else SourcedBBFChild.sourced (m i) (fun j => (e i j : Q[Γ])) (v i)
    let K i := if m i = 0 then d.liftedInput V τ ρ s i else d.liftedSourcedInput (F i) χ ρ s i
    let Kq i := (child i).kernel τ κ s (d.degree i) (d.color i) (d.length i)
    let G (l b : JetLeg × (ℤ × ℤ)) := τ (infraredLabelFlavor l.1.1) (l.2 - b.2) *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l.1, l.2 - b.2) (b.1, 0)
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (Summable (fun y : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) =>
      ∑ h, sourcedLiftedHistoryMass d.family h G K e κ s y)) →
    jetKernelOneStepNormalizedContraction d.family J Kq α x -
      (∑' y : {y : Fin d.external → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i},
        jetKernelOneStepNormalizedContraction d.family G K α y.val) =
      jetKernelOneStepDatumNormalization d.family *
        (∑ z : Fin (d.pairs + d.pairs) → JetLeg × Q[Γ],
          ∑' y : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))),
            sourcedMixedWordScore Γ d.family K G root m (jetKernelOneStepCovariance J z) y.val) := by
  intro s hs τ χ phase hV hphase hF hv U child K Kq G J hmass
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  have hχ (a : JetLeg) (y : ℤ × ℤ) : ‖χ a y‖ = 1 := by
    dsimp only [χ]
    split_ifs
    · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
    · exact hτ _ _
  refine sourceRGShellBounds_mixedDatum_sub_periodized_eq_scoreSum_of_input_of_mass Γ τ hτ
    D k κ c₁ cΓ cGram g hm hg hcost d.family heven K Kq root e hroot pivot ?_ ?_ ?_ hκ α x hmass
  · intro i hi β y t
    simpa only [K, ite_eq_left hi] using d.liftedInput_translate V θ ρ s i β y t
  · intro i hi β u
    simpa only [K, Kq, child, ite_eq_left hi, SourcedBBFChild.kernel,
      SourcedBBFChild.input, JetKernelOneStepColorDatum.quotientInput] using
      d.quotientInput_hasSum_at_pivot V Γ θ hθ κ ρ s hκ hρ hs hV i β u (pivot i) hphase
  · intro i hi β u
    simpa only [K, Kq, child, ite_eq_right hi] using
      d.sourcedChild_hasSum_of_gaugedPeriodization i Γ (fun j => (e i j : Q[Γ])) (F i) (v i) τ χ hχ
        κ ρ s hρ hs (hv i hi) β u (planarSourcedJetRow_summable_of_norm_lt_top (e i) (F i) 2 κ ρ s
          hκ hρ hs (hF i hi) (d.degree i) _)

end TiltedIsing.Impl.RG
