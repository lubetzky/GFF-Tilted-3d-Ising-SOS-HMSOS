-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarNativeChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellCappedPlanarComparison
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarForcingRate
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridWindingFields
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Classical Packet3 Transfer Weak51
open scoped ENNReal InnerProductSpace

/-- The capped physical comparison for the running source includes the full
planar successor on the same gauged rows. The rate and line reserve precede
the matched member and the support of the ordered source word. -/
theorem runningSource_cappedPlanarOrders_of_pinnedNorm_and_ordinaryWickBudget
    (H I lo κ c₁ cΓ a s₀ cap : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) (hs₀ : 0 < s₀)
    (hcap : 0 < cap) :
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ c L q factor : ℝ, 0 < c ∧ c ≤ cap ∧ 0 ≤ L ∧ 0 < q ∧ 0 < factor ∧
    ∀ sites : Finset (ℤ × ℤ), ∃ N₀ : ℕ,
    ∀ {Fam : Weak51.Family} {β x y : ℝ} {hβ : β ∈ (Fam.D.slice β).betaRange}
      {hx : (x, y) ∈ Fam.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hβ hx w d),
    let D := T.native
    ‖jetAdaptedMomentumInverse D‖ ≤ I →
    ∀ S : RGTorusShape, rgTorusShapeNorm S ≤ H → N₀ ≤ (S.scale : ℕ) →
    let Γ := torusFirstStepModePeriodLattice S
    ∀ {nd : ℕ}, (Fin nd ≃ FiniteVolumeBBFGrid Γ) →
    ∀ j : ℕ, let s := infraredScale D.shell j
    s ≤ s₀ → lo ≤ (S.scale : ℝ) * s →
    ∀ K Cp : ℝ, 0 ≤ Cp → κ + c + a * Real.sqrt (Real.sqrt 2) ≤ K →
    SourceRGShellBounds D j K c₁ cΓ (T.shells j) →
    (∀ (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing D (T.shells j)).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K s z ≤ Cp * s ^ (1 + (l.2.order + m.2.order))) →
    ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
    ∀ (ρ : ℝ) (hρ : 0 < ρ),
    let ζ := T.prescription.normalization j
    ζ ≠ 0 →
    ∀ {m : ℕ} (e : Fin m → ℤ × ℤ), 0 < m → (∀ i, e i ∈ sites) →
    ∀ {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E) (R : NNReal),
    let V := sourceRGSourceFreeInput D T.shells T.prescription T.compensated j
    let δ := sourceRGSourceFieldDifference D T.shells T.prescription T.compensated T.sourceField
    let F := fun f => δ j A (f + 2)
    let W := planarSourcedJetRowNorm e F 2 (κ + c) ρ s
    W < ⊤ →
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ (l : JetLeg) := if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (χ (α i.succ)).compAddMonoidHom Γ.subtype
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let eQ := fun i => (e i : (ℤ × ℤ) ⧸ Γ)
    ∀ (hκIn : 0 ≤ κ + c) (hV : V.FiniteAt (κ + c) ρ s)
      (hphase : ∀ n α i γ, ‖phase n α i γ‖ = 1)
      (v : SourcedJetChart Γ),
    sourcedJetChartDecode Γ eQ 2 (κ + c) ρ s v =
      (fun n α xx => (∏ i, χ (α i) (infraredTorusImageEquiv Γ (xx i, 0))) *
        planarSourcedPeriodization Γ (fun _ α i => (χ (α i)).compAddMonoidHom Γ.subtype)
          F n α xx) →
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 →
    (c₁ / cg) * (V.normAt (κ + c) ρ s).toReal +
      s ^ 2 * ((Cp / cg) * factor) * W.toReal ≤ 1 →
    SourceRGOrdinaryWickWordBudget (sourceRGPairing D T.shells j) (T.runningSourceInput j E) ρ s ζ R →
    let b := V.periodizedChart Γ phase hphase (κ + c) ρ s hκIn hρ hs hV
    let J := finiteVolumeJetBBFUnitPairing Γ τ (T.shells j) s (cg * s)
    let reserved (r : ℕ) := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      ∑ dg : Fin (r + 1) → Fin (2 * nd),
        sourcedBBFReservedColorChartSum Γ τ eQ κ (κ + c) ρ s cg hρ hs ζ J
          (fun i => (dg i).val) (fun i => if a i then .sourced m eQ v else .bulk b)
    let plane (r : ℕ) := ∑' dg : Fin (r + 1) → ℕ,
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        periodizedSourcedBBFColorChartSum Γ e D j (T.shells j) θ κ ρ cg hρ ζ V F m dg a
    Summable (fun r => ‖reserved r‖) ∧ Summable (fun r => ‖plane r‖) ∧
    ‖(∑' r, reserved r) - ∑' r, plane r‖ ≤
      L * Real.exp (-q * Real.sqrt ((S.scale : ℝ) * s)) * W.toReal ∧
    ∀ n (α : Fin (n + 2) → JetLeg) (xx : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ),
    sourcedJetChartDecode Γ eQ 2 κ ρ (s / 2)
      (sourcedJetChartAlternating Γ eQ 2 κ ρ (s / 2) hρ (half_pos hs) (∑' r, plane r)) n α xx =
      (∏ i, χ (α i) (infraredTorusImageEquiv Γ (xx i, 0))) *
        planarSourcedPeriodization Γ (fun _ α i => (χ (α i)).compAddMonoidHom Γ.subtype)
          (fun f => δ (j + 1) A (f + 2)) n α xx := by
  intro cg
  obtain ⟨B, c, fD, rate, hB, hc, hcCap, hfD, hRate, hComp⟩ :=
    sourceRGShellBounds_physicalMixedConnectedSeries_sub_fullPlanar_norm_le_of_pinnedNorm_uniform_of_rateCap
      H I lo κ c₁ cΓ a s₀ cap hH hI hlo hκ hc₁ hcΓ ha hs₀ hcap
  obtain ⟨fP, hfP, hPointBudget⟩ := windingImagePoint_uniform hH hlo ha
  let q := min (c * Real.sqrt ((4 * H)⁻¹ / (4 * Real.sqrt 2)))
    (min (c * Real.sqrt ((8 * H)⁻¹)) rate)
  let L := 6 * (max (250 * (B * c₁ / cg)) 2 + 2)
  have hcost : cΓ ≤ cg := le_max_left _ _
  have hcg := hcΓ.trans_le hcost
  have hGeom {s N w : ℝ} (hw : 0 ≤ w) :=
    sourcedChart_planarForcing_le_of_geometry
      (c := c) (rate := rate) (L := B) (c₁ := c₁) (cg := cg) (s := s) (N := N) (w := w)
      (zero_lt_one.trans_le hH) hc hRate hw
  obtain ⟨hq, hL, _⟩ := hGeom (s := 0) (N := 0) (w := 0) le_rfl
  refine ⟨c, L, q, max fD fP, hc, hcCap, hL, hq, hfD.trans_le (le_max_left _ _), ?_⟩
  intro sites
  obtain ⟨N₀, hComp⟩ := hComp sites
  refine ⟨N₀, ?_⟩
  intro Fam β x y hβ hx w d T D hInv S hShape hSize Γ nd grid j s hscale hStop K Cp hCp hK
    hShell hPoint θ hθ ρ hρ ζ hζ m e hm he E A R V δ F W hW τ χ phase hs eQ hκIn hV
    hphase v hv hReserve hSmall hWick b J reserved plane
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  obtain ⟨_, _, hShell', hPlanarPoint, _⟩ := hPointBudget S hShape D j hCp
    (T.shells j) hShell hPoint hStop τ hτ cg hcg κ c hκ.le hc.le hK
  have hBudget {f : ℝ} (hf : f ≤ max fD fP) :
      (c₁ / cg) * (V.normAt (κ + c) ρ s).toReal +
        s ^ 2 * ((Cp / cg) * f) * W.toReal ≤ 1 :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hf (div_nonneg hCp hcg.le)) (sq_nonneg s))
      ENNReal.toReal_nonneg)).trans hSmall
  obtain ⟨hReserved, hPlane, hDiff, _⟩ :=
    hComp D hInv S hShape hSize grid j (T.shells j) hscale hStop hShell' K Cp hCp hK
      hShell hPoint θ hθ ρ hρ ζ hζ e hm he V F hW hκIn hV hphase v hv hReserve
      (hBudget (le_max_left _ _))
  have hPoint' (l m : JetLeg × (ℤ × ℤ)) :
      ‖finiteVolumeBBFLiftedUnitPairing D τ (T.shells j) s cg l m‖ *
        jetKernelOneStepLineWeight (κ + c) s (l.2 - m.2) ≤ (Cp / cg) * fP := by
    simpa only [finiteVolumeBBFLiftedUnitPairing, sub_zero] using hPlanarPoint l.1 m.1 (l.2 - m.2)
  refine ⟨hReserved, hPlane, hDiff.trans (hGeom ENNReal.toReal_nonneg).2.2, ?_⟩
  exact T.runningSource_planarChartSum_decode_eq_gaugedSucc_of_pinned_norm_and_ordinaryWickBudget
    j Γ e hm θ hθ κ c ρ cg c₁ cΓ ((Cp / cg) * fP) hκ.le hc.le hρ hcg hc₁.le hcost
    (mul_nonneg (div_nonneg hCp hcg.le) hfP.le) hShell' hζ A R hV hW hPoint' hReserve
    (hBudget (le_max_right _ _)) hWick

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
