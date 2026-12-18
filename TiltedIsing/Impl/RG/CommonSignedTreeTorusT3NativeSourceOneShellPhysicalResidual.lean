-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSelectedProfiles
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedScoreBound
public import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation

/-! # Physical residual estimate for a selected sourced shell datum

The period basis, Gram cost and weighted line mass are the common physical
ones on shells through the stop. The planar child masses retain the fixed
source locations, as in the lifted trees of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`].
-/

public section

open Classical
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Transfer

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The weighted zero-child-shift part of the mixed score. -/
@[expose] noncomputable def sourcedMixedResidualMass
    (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ) (κ s : ℝ)
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) : ℝ :=
  let π (z : JetLeg × (ℤ × ℤ)) := (z.1, (z.2 : Q[Γ]))
  let C := jetKernelOneStepCovariance G (fun j => v (Fin.castAdd n j))
  let D := jetKernelOneStepCovariance (fun l m => J (π l) (π m))
    (fun j => v (Fin.castAdd n j))
  ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
    (4 / 5 : ℝ) ^ (q + q + n) * ((s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt
      (s * quotientTupleDiameter Γ (Sum.elim (fun i => (eOut i : Q[Γ]))
        (fun i => (π (v (Fin.natAdd (q + q) i))).2))))) *
      ‖jetKernelOneStepInputProduct a K v *
        (sourcedTreeLines a G h v *
          (sourcedResidualIntegral a h D - sourcedResidualIntegral a h C))‖

/-- The physical Gram and line estimates bound the full residual mass using
the same colour masses as the selected child-shift estimate. -/
theorem sourceRGShellBounds_physicalMixedResidualMass_le_of_norm
    (D : AdaptedInfraredCutoffData) (H I lo κ c₁ cΓ : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hD : ‖jetAdaptedMomentumInverse D‖ ≤ I) :
    let b := (4 * H)⁻¹
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ L c : ℝ, 0 < L ∧ 0 < c ∧
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ),
      let s := infraredScale D.shell k
      let Γ := torusFirstStepModePeriodLattice T
      lo ≤ (T.scale : ℝ) * s → SourceRGShellBounds D k (κ + c) c₁ cΓ g →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
        (ρ : ℝ), 0 < ρ →
      ∀ (V : Fin (r + 1) → JetKernel D.shell.p), (∀ i, (V i).FiniteAt (κ + c) ρ s) →
      ∀ (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
        (F : Fin (r + 1) → PlanarSourcedJetRows),
      (∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 (κ + c) ρ s < ⊤) →
      (∀ i, Even (d.degree i + 2)) →
      ∀ (root : Fin (r + 1)), 0 < m root →
      ∀ (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
        {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ), Set.range eOut ⊆ ⋃ i, Set.range (e i) →
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let K i := if m i = 0 then d.liftedInput V τ ρ s i else d.liftedSourcedInput (F i) χ ρ s i
    let u (i : Fin (r + 1)) : ℂ :=
      ((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2) : ℝ) : ℂ)
    let Nm i := if m i = 0 then (d.family.words i).length.factorial * d.inputMass V (κ + c) s u i
      else (d.degree i + 2).factorial *
        (∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm (e i) (F i) (κ + c) ρ s
          (d.color i) a x)).toReal
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    let R := sourcedMixedResidualMass Γ d.family K G J eOut κ s
    Summable R ∧ (∑' v, R v) ≤
      (max (250 * (L * c₁ / cg)) 2 *
        Real.exp (-c * Real.sqrt (s * (b * (T.scale : ℝ) / (4 * Real.sqrt 2))))) *
      ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
        Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
          Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) : ℝ) *
        ((∏ i, Nm i) * (c₁ / cg) ^ r)) := by
  intro b cg
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hb : 0 < b := by dsimp only [b]; positivity
  have hb₁ : b ≤ 1 := by
    dsimp only [b]
    apply inv_le_one_of_one_le₀
    linarith
  obtain ⟨L, c, hL, hc, hres⟩ :=
    sourceRGShellBounds_sourcedLiftedDatum_weighted_defect_le D κ b lo hκ hb hb₁ hlo
  obtain ⟨cost, Λ, hcost, hbase, hΛ, hcostEq, hΛEq, hbudget⟩ :=
    lastMode_physicalShellBudget_of_reservedBounds H I lo c₁ cΓ hH₀ hI hlo hc₁ hcΓ
  change cost = cg at hcostEq
  subst cost
  subst Λ
  refine ⟨L, c, hL, hc, ?_⟩
  intro T hT k g s Γ hstop hg θ hθ r d ρ hρ V hV m e F hF heven root hroot pivot m₀ eOut hOut
    τ χ K u Nm G J R
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hradius := lastMode_outerShell_chartRadius_lt_pi D k
  have hwick : jetWickAdaptedRadius D k < Real.pi := by
    unfold jetWickAdaptedRadius
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hradius
    change 2 * s ≤ 4 * s
    linarith only [hs]
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  obtain ⟨hline, _, A, B, hJ, hA, hB⟩ :=
    hbudget T hT D hD k κ c hc.le g hwick hg τ hτ hstop
  have hweak := lastMode_sourceShellBounds_weakenWeight hκ.le (le_add_of_nonneg_right hc.le) hg
  obtain ⟨hMass, _, hdom, hRoot, _⟩ := d.mixedAnchor_profiles_of_norm Γ θ hθ
    (κ + c) ρ s hρ hs V hV m e F hF heven root hroot pivot
  let G₀ (l m : JetLeg × (ℤ × ℤ)) := τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
    jetKernelOneStepUnitPairing s cg (sourceRGShellPairing D g).value l m
  have hG : G₀ = G := by
    funext l m
    simp only [G₀, G, finiteVolumeBBFLiftedUnitPairing, jetKernelOneStepUnitPairing,
      jetKernelOneStepJetPairing, sourceRGShellPairing, jetKernelOneStepShellPairingData,
      jetKernelOneStepShellPairing, sub_zero]
  have hlS (l b : JetLeg) : Summable (fun z => ‖G₀ (l, z) (b, 0)‖ *
      jetKernelOneStepLineWeight (κ + c) s z) := by
    rw [hG]
    exact (hline l b).1
  have hlB (l b : JetLeg) : (∑' z, ‖G₀ (l, z) (b, 0)‖ *
      jetKernelOneStepLineWeight (κ + c) s z) ≤ (c₁ / cg) / s ^ 2 := by
    rw [hG]
    exact (hline l b).2
  have h := hres Γ (lastMode_shellPeriodBasis T) (T.scale : ℝ) (by positivity)
    (lastMode_shellPeriodBasis_lower T hH₀ hT) τ hτ k c₁ cΓ cg g hradius hweak hbase hstop
    A B hJ hA hB (c₁ / cg) (div_nonneg hc₁.le hcost.le)
    hlS hlB d.family root pivot K e eOut hOut
    _ Nm (fun i _ => hdom i) (fun i _ => (hMass i).summable)
    (fun i _ => (hMass i).tsum_eq.le) hRoot.summable hRoot.tsum_eq.le
  dsimp only at h
  rw [show (fun l m : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
    jetKernelOneStepUnitPairing s cg (sourceRGShellPairing D g).value l m) = G from hG] at h
  dsimp only [R, sourcedMixedResidualMass, sourcedTreeLines, sourcedResidualIntegral, J, s]
  exact h

end TiltedIsing.Impl.RG
