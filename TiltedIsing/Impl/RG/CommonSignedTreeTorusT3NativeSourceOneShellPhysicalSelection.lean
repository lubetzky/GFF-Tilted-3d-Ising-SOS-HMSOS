-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPhysicalScoreChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedSelectionCount
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSourceLocality
import Mathlib.Tactic

/-! # Selection and colour sum on the physical shell -/

public section

open Classical
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Transfer

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The signed mixed score of one actual colour and retention pattern in
the half-scale chart. The external positions and sources are absolute. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.mixedScoreChart
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (κ ρ cg : ℝ) (hρ : 0 < ρ) (ζ : ℂ)
    (V : Fin (r + 1) → JetKernel D.shell.p) (F : Fin (r + 1) → PlanarSourcedJetRows)
    (root : Fin (r + 1)) (m : Fin (r + 1) → ℕ) : SourcedJetChart Γ :=
  let s := infraredScale D.shell k
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  let χ (a : JetLeg) := if a.1.val % 2 = 0 then
    (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
  let K i := if m i = 0 then d.liftedInput V τ ρ s i else d.liftedSourcedInput (F i) χ ρ s i
  let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
  let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
  let π (z : JetLeg × (ℤ × ℤ)) := (z.1, (z.2 : Q[Γ]))
  sourcedBBFRescaledRowChart Γ (fun i => (eOut i : Q[Γ])) κ ρ s cg hρ
    (div_pos D.shell.dStar.property (by positivity)) ζ (r := r) (q := d.pairs) d.nonconstant
    (fun α y => jetKernelOneStepDatumNormalization d.family *
      ∑ z : Fin (d.pairs + d.pairs) → JetLeg × Q[Γ],
        ∑' v : SourcedWordFiber Γ (Fin.append z (fun j => (α j, y j))),
          sourcedMixedWordScore Γ d.family K G root m
            (jetKernelOneStepCovariance J (fun j => π (v.val (Fin.castAdd d.external j)))) v.val)

/-- The physical mixed comparison summed over all selections and colours
at one complete degree vector. The fixed source sites enter only the size
threshold for the shift separation. -/
theorem sourceRGShellBounds_physicalMixedSelection_sum_norm_le_of_norm
    (D : AdaptedInfraredCutoffData) (H I lo κ c₁ cΓ : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hD : ‖jetAdaptedMomentumInverse D‖ ≤ I) :
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ L c : ℝ, 0 < L ∧ 0 < c ∧
      ∀ sites : Finset (ℤ × ℤ), ∃ N₀ : ℕ,
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ (T.scale : ℕ) →
      ∀ (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ),
      let s := infraredScale D.shell k
      let Γ := torusFirstStepModePeriodLattice T
      lo ≤ (T.scale : ℝ) * s → SourceRGShellBounds D k (κ + c) c₁ cΓ g →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ (ρ : ℝ) (hρ : 0 < ρ) (ζ : ℂ), ζ ≠ 0 →
      ∀ {r : ℕ} (dg : Fin (r + 1) → ℕ) (V : Fin (r + 1) → JetKernel D.shell.p),
      (∀ i, (V i).FiniteAt (κ + c) ρ s) →
      ∀ (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
        (F : Fin (r + 1) → PlanarSourcedJetRows),
      (∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 (κ + c) ρ s < ⊤) →
      (∀ i j, e i j ∈ sites) → ∀ (root : Fin (r + 1)), 0 < m root →
      ∀ {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ), Set.range eOut ⊆ ⋃ i, Set.range (e i) →
      let E := Fintype.piFinset (fun i => Finset.range (dg i + 2 + 1))
      let w := max (250 * (L * c₁ / cg)) 2 *
        Real.exp (-c * Real.sqrt (s * ((4 * H)⁻¹ * (T.scale : ℝ) / (4 * Real.sqrt 2)))) +
        Real.exp (-(c * Real.sqrt (s * ((T.scale : ℝ) / (8 * H)))))
      let A := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
      let B := (5 / 4 : ℝ) * (Real.sqrt cg / ρ)
      let M (i : Fin (r + 1)) := sourcedMixedPlanarColorMass (e i) (V i) (F i) (κ + c) ρ s (dg i)
      (∑ b : {b // b ∈ E}, ∑ S, ∑ a,
        ‖(jetKernelOneStepDatumOfFiber (by omega) dg b.val S a).mixedScoreChart Γ eOut D k g θ
          κ ρ cg hρ ζ V F root m‖) ≤
        w * (jetKernelOneStepCountedBranching (fun i => dg i + 2) A B (c₁ / cg) *
          ∏ i, ∑ a, M i a) := by
  intro cg
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hcg : 0 < cg := hcΓ.trans_le (le_max_left _ _)
  obtain ⟨L, c, hL, hc, hselected⟩ :=
    sourceRGShellBounds_physicalMixedScoreChart_norm_le_of_norm D H I lo κ c₁ cΓ hH hI hlo
      hκ hc₁ hcΓ hD
  refine ⟨L, c, hL, hc, ?_⟩
  intro sites
  obtain ⟨N₀, hsites⟩ := sourcedChildShift_separation_on_large_tori sites H hH₀
  refine ⟨N₀, ?_⟩
  intro T hT hN k g s Γ hstop hg θ hθ ρ hρ ζ hζ r dg V hV m e F hF he root hroot m₀ eOut hOut
    E w A B M
  refine sourcedMixedSelection_sum_norm_le_of_selected_bounds dg m e V F (κ + c) ρ s
    A B (c₁ / cg) w (by dsimp [A]; positivity) (by dsimp [B]; positivity)
    (div_nonneg hc₁.le hcg.le) ?_ _ ?_
  · dsimp only [w]
    exact add_nonneg (mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  · intro b S a
    let dat := jetKernelOneStepDatumOfFiber (by omega) dg b.val S a
    let pivot (i : Fin (r + 1)) : Fin (dat.family.words i).length :=
      Fin.cast (dat.length i).symm ⟨0, by omega⟩
    have hsep (i : Fin (r + 1)) (j : Fin (m i)) (j₀ : Fin (m root)) (γ : Γ) (hγ : γ ≠ 0) :
        (T.scale : ℝ) / (8 * H) ≤ ‖rgIntegerDisplacement (e i j + γ.val - e root j₀)‖ :=
      hsites T hN hT _ (he i j) _ (he root j₀) γ hγ
    have hb := hselected T hT k g hstop hg θ hθ dat ρ hρ V hV m e F hF dat.even root hroot
      pivot eOut hOut ((T.scale : ℝ) / (8 * H)) hsep ζ hζ
    refine hb.trans_eq (dat.mixedScoreFactor_eq A B (c₁ / cg) _ _ (fun i => M i (a.val i))
      _ (fun i => ?_))
    exact dat.mixedPlanarColorMass_mul_factorial i (e i) V (F i) (κ + c) ρ s

end TiltedIsing.Impl.RG
