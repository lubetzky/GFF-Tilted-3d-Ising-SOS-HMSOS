-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSharedInput
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Physical torus and periodized planar colour charts -/

public section

open Classical
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Transfer

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The selected planar contraction, periodized over all retained field positions
and encoded at the output scale. The source positions use the same fixed lift. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.periodizedMixedChart
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (κ ρ cg : ℝ) (hρ : 0 < ρ) (ζ : ℂ)
    (V : Fin (r + 1) → JetKernel D.shell.p) (F : Fin (r + 1) → PlanarSourcedJetRows)
    (m : Fin (r + 1) → ℕ) : SourcedJetChart Γ :=
  let s := infraredScale D.shell k
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  let χ (a : JetLeg) := if a.1.val % 2 = 0 then
    (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
  let K i := if m i = 0 then d.liftedInput V τ ρ s i else d.liftedSourcedInput (F i) χ ρ s i
  let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
  sourcedBBFRescaledRowChart Γ (fun i => (eOut i : Q[Γ])) κ ρ s cg hρ
    (div_pos D.shell.dStar.property (by positivity)) ζ (r := r) (q := d.pairs) d.nonconstant
    (fun α x => ∑' y : {y : Fin d.external → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i},
      jetKernelOneStepNormalizedContraction d.family G K α y.val)

/-- The torus colour chart and the summed periodized planar contractions differ
by the counted mixed score. Each incoming chart is shared across all selections.
Incoming coefficients are decoded at the reserved spatial weight and outgoing
coefficients are encoded at the receiving weight. -/
theorem sourceRGShellBounds_physicalMixedColorChart_sub_norm_le_of_norm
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
      ∀ (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
        (F : Fin (r + 1) → PlanarSourcedJetRows),
      (∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 (κ + c) ρ s < ⊤) →
      (∀ i j, e i j ∈ sites) → ∀ (root : Fin (r + 1)), 0 < m root →
      ∀ {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ), Set.range eOut ⊆ ⋃ i, Set.range (e i) →
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let χ (a : JetLeg) := if a.1.val % 2 = 0 then
        (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
      let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
        (χ (a j.succ)).compAddMonoidHom Γ.subtype
      ∀ (hκIn : 0 ≤ κ + c) (hV : ∀ i, (V i).FiniteAt (κ + c) ρ s)
        (hphase : ∀ n a j γ, ‖phase n a j γ‖ = 1),
      ∀ (v : Fin (r + 1) → SourcedJetChart Γ),
      (∀ i, m i ≠ 0 → sourcedJetChartDecode Γ (fun j => (e i j : Q[Γ])) 2 (κ + c) ρ s (v i) =
        fun n a x => (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
          planarSourcedPeriodization Γ (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype)
            (F i) n a x) →
      let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      let U := fun i => (V i).periodizedChart Γ phase hphase (κ + c) ρ s
        hκIn hρ hs (hV i)
      let child i := if m i = 0 then SourcedBBFChild.bulk (U i)
        else SourcedBBFChild.sourced (m i) (fun j => (e i j : Q[Γ])) (v i)
      let E := Fintype.piFinset (fun i => Finset.range (dg i + 2 + 1))
      let w := max (250 * (L * c₁ / cg)) 2 *
        Real.exp (-c * Real.sqrt (s * ((4 * H)⁻¹ * (T.scale : ℝ) / (4 * Real.sqrt 2)))) +
        Real.exp (-(c * Real.sqrt (s * ((T.scale : ℝ) / (8 * H)))))
      let A := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
      let B := (5 / 4 : ℝ) * (Real.sqrt cg / ρ)
      let M (i : Fin (r + 1)) := sourcedMixedPlanarColorMass (e i) (V i) (F i) (κ + c) ρ s (dg i)
      let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
      ‖(∑ b : {b // b ∈ E}, ∑ S, ∑ a,
        let d := jetKernelOneStepDatumOfFiber (by omega) dg b.val S a
        sourcedBBFRescaledDatumChart Γ (fun i => (eOut i : Q[Γ])) κ ρ s cg hρ hs ζ
          d.nonconstant d.family J
          (fun i => (child i).kernel τ (κ + c) s (d.degree i) (d.color i) (d.length i))) -
        (∑ b : {b // b ∈ E}, ∑ S, ∑ a,
        (jetKernelOneStepDatumOfFiber (by omega) dg b.val S a).periodizedMixedChart Γ eOut D k g θ
          κ ρ cg hρ ζ V F m)‖ ≤
        w * (jetKernelOneStepCountedBranching (fun i => dg i + 2) A B (c₁ / cg) *
          ∏ i, ∑ a, M i a) := by
  intro cg
  obtain ⟨L, c, hL, hc, hcount⟩ :=
    sourceRGShellBounds_physicalMixedSelection_sum_norm_le_of_norm D H I lo κ c₁ cΓ hH hI hlo
      hκ hc₁ hcΓ hD
  refine ⟨L, c, hL, hc, ?_⟩
  intro sites
  obtain ⟨N₀, hN₀⟩ := hcount sites
  refine ⟨N₀, ?_⟩
  intro T hT hN k g s Γ hstop hg θ hθ ρ hρ ζ hζ r dg V m e F hF he root hroot
    m₀ eOut hOut τ χ phase hκIn hV hphase v hv hs U child E w A B M J
  have hcg : cΓ ≤ cg := le_max_left _ _
  refine (?_ : _ ≤ ∑ b : {b // b ∈ E}, ∑ S, ∑ a,
      ‖(jetKernelOneStepDatumOfFiber (by omega) dg b.val S a).mixedScoreChart Γ eOut D k g θ
          κ ρ cg hρ ζ V F root m‖).trans
    (hN₀ T hT hN k g hstop hg θ hθ ρ hρ ζ hζ dg V hV m e F hF he root hroot eOut hOut)
  simp only [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  let d := jetKernelOneStepDatumOfFiber (by omega) dg b.val S a
  exact le_of_eq (congrArg norm (d.physicalChart_sub_eq_mixedScore_of_decoded_rows Γ D k g θ hθ
    κ (κ + c) ρ c₁ cΓ cg hκIn hρ ζ hg hcg V m e F root hroot eOut hV hphase hF v hv))

end TiltedIsing.Impl.RG
