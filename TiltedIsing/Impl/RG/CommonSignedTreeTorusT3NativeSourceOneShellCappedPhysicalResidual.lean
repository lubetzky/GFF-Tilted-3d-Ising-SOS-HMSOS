-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedResidual
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellCappedPinnedResidual
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedProfileSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftLineFibres
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridWindingFields
import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
public import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget

/-! # Physical lifted residual with the sourced nonroot area factors -/

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory Transfer
open scoped InnerProductSpace

local notation "Q[" Γ "]" => ((ℤ × ℤ) ⧸ Γ)

/-- Sum the physical residual comparison with absolute sourced profiles and
the uniform quotient Gram and planar parent-line bounds at the capped reserve. -/
theorem sourceRGShellBounds_physicalMixedResidualMass_le_of_pinnedNorm_uniform_of_rateCap
    (H I lo κ c₁ cΓ a cap : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) (hcap : 0 < cap) :
    let b := (4 * H)⁻¹
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ L c factor : ℝ, 0 < L ∧ 0 < c ∧ c ≤ cap ∧ 0 < factor ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ),
      let s := infraredScale D.shell k
      let Γ := torusFirstStepModePeriodLattice T
      lo ≤ (T.scale : ℝ) * s → SourceRGShellBounds D k (κ + c) c₁ cΓ g →
      ∀ (Krate Cp : ℝ), 0 ≤ Cp → κ + c + a * Real.sqrt (Real.sqrt 2) ≤ Krate →
      SourceRGShellBounds D k Krate c₁ cΓ g →
      (∀ (l m : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight Krate s z ≤ Cp * s ^ (1 + (l.2.order + m.2.order))) →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
        (ρ : ℝ), 0 < ρ →
      ∀ (V : Fin (r + 1) → JetKernel D.shell.p), (∀ i, (V i).FiniteAt (κ + c) ρ s) →
      ∀ (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
        (F : Fin (r + 1) → PlanarSourcedJetRows),
      (∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 (κ + c) ρ s < ⊤) →
      (∀ i, Even (d.degree i + 2)) →
      ∀ (root : Fin (r + 1)), 0 < m root →
      ∀ (_pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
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
    let pins := Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ root} => m i.val ≠ 0)
    let R := sourcedMixedResidualMass Γ d.family K G J eOut κ s
    (∀ l m q, (∑' z : {z : ℤ × ℤ // (z : Q[Γ]) = q},
      ‖G (l, z.val) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z.val) ≤ (Cp / cg) * factor) ∧
    Summable R ∧ (∑' v, R v) ≤
      (max (250 * (L * c₁ / cg)) 2 *
        Real.exp (-c * Real.sqrt (s * (b * (T.scale : ℝ) / (4 * Real.sqrt 2))))) *
      ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
        Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
          Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) : ℝ) *
        ((∏ i, Nm i) * ((∏ _ ∈ pins, s ^ 2 * ((Cp / cg) * factor)) *
          ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, c₁ / cg))) := by
  intro b cg
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hb : 0 < b := by dsimp only [b]; positivity
  have hb₁ : b ≤ 1 := by
    dsimp only [b]
    apply inv_le_one_of_one_le₀
    linarith
  obtain ⟨L, c, hL, hc, hcCap, hres⟩ :=
    sourceRGShellBounds_sourcedLiftedDatum_weighted_defect_le_of_pinnedProfiles_of_rateCap
      I κ b lo cap hI hκ hb hb₁ hlo hcap
  obtain ⟨cost, Λ, hcost, hbase, hΛ, hcostEq, hΛEq, hbudget⟩ :=
    lastMode_physicalShellBudget_of_reservedBounds H I lo c₁ cΓ hH₀ hI hlo hc₁ hcΓ
  change cost = cg at hcostEq
  subst cost
  subst Λ
  obtain ⟨factor, hFactor, hPointBudget⟩ := windingImagePoint_uniform hH hlo ha
  refine ⟨L, c, factor, hL, hc, hcCap, hFactor, ?_⟩
  intro D hD T hT k g s Γ hstop hg Krate Cp hCp hRate hShell hPoint θ hθ r d ρ hρ V hV m e F hF heven root hroot pivot m₀ eOut hOut
    τ χ K u Nm G J pins R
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
  obtain ⟨hMass, _, hdom, _, _⟩ := d.mixedAnchor_profiles_of_norm Γ θ hθ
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
  obtain ⟨_, _, _, hPlanarPoint, hImagePoint⟩ := hPointBudget T hT D k hCp g hShell hPoint
    hstop τ hτ cg hcost 0 (κ + c) le_rfl (add_nonneg hκ.le hc.le)
    (by simpa only [zero_add] using hRate)
  refine ⟨?_, ?_⟩
  · intro l m q
    have he := finiteVolumeBBFLiftedUnitPairing_fiber_tsum_eq_imageEnvelope Γ D k (κ + c)
      cg hcost τ hτ g l m q
    refine he.le.trans ?_
    simpa only [finiteVolumeJetBBFLineWeight, zero_mul, Real.exp_zero, mul_one] using hImagePoint l m q
  have hPoint' (l m : JetLeg × (ℤ × ℤ)) :
      ‖G₀ l m‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - m.2) ≤ (Cp / cg) * factor := by
    have hMove : G₀ l m = G₀ (l.1, l.2 - m.2) (m.1, 0) := by
      simp only [G₀, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing,
        sourceRGShellPairing, jetKernelOneStepShellPairingData,
        jetKernelOneStepShellPairing, sub_zero]
    rw [hMove, hG]
    simpa only [zero_add] using hPlanarPoint l.1 m.1 (l.2 - m.2)
  have hAbs (i : Fin (r + 1)) (hi : i = root ∨ ∃ j : pins, j.val.val = i) :
      HasSum (fun p : {y : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0} × (ℤ × ℤ) =>
        (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
          (Sum.elim (e i) (fun j => (p.1.val j).2 + p.2)))) *
        ‖K i (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖) (Nm i) := by
    have hi' : m i ≠ 0 := by
      rcases hi with hi | ⟨j, hj⟩
      · rw [hi]
        exact hroot.ne'
      · rw [← hj]
        exact (Finset.mem_filter.mp j.property).2
    exact d.mixedAnchor_absolute_hasSum_of_norm θ hθ (κ + c) ρ s hρ hs V m e F i
      hi' (hF i hi') (heven i) (pivot i)
  have hgeom := hres D hD Γ (lastMode_shellPeriodBasis T) (T.scale : ℝ) (by positivity)
    (lastMode_shellPeriodBasis_lower T hH₀ hT) τ hτ k c₁ cΓ cg g hradius hweak hbase hstop A B
  have hspatial := hgeom hJ hA hB (c₁ / cg) ((Cp / cg) * factor)
    (div_nonneg hc₁.le hcost.le) (mul_nonneg (div_nonneg hCp hcost.le) hFactor.le)
    hPoint' hlS hlB (r := r) (q := d.pairs) (n := d.external)
  let Ahat (i : Fin (r + 1)) (y : {y : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}) : ℝ :=
    let profile (t : ℤ × ℤ) :=
      (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => (y.val j).2 + t)))) *
        ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖
    if m i = 0 then profile 0 else ∑' t, profile t
  have hword := hspatial d.family root pivot K e eOut hOut pins Ahat Nm
  have h := hword (fun i _ => hdom i.val) (fun i _ => (hMass i.val).summable)
    (fun i _ => (hMass i.val).tsum_eq.le) (fun i hi => (hAbs i hi).summable)
    (fun i hi => (hAbs i hi).tsum_eq.le)
  dsimp only at h
  rw [show (fun l m : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
    jetKernelOneStepUnitPairing s cg (sourceRGShellPairing D g).value l m) = G from hG] at h
  dsimp only [R, sourcedMixedResidualMass, sourcedTreeLines, sourcedResidualIntegral, J, s]
  exact h

end TiltedIsing.Impl.RG
