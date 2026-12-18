-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartCappedPlanarSuccessor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedPlanar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedPlanarActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridPhase
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeDegreeCaps
import Mathlib.Tactic.Positivity

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Transfer Weak51
open scoped Classical ENNReal NNReal

/-- Use the original physical grid and the two encodings of the running planar
field to supply the regular reserved orders and the outgoing decoded row. -/
theorem runningSource_stoppedRegularOrders_of_pinnedMass
    (H I lo κ c₁ cΓ a sMax cap : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) (hsMax : 0 < sMax)
    (hcap : 0 < cap) :
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ c L q factor : ℝ, 0 < c ∧ c ≤ cap ∧ 0 ≤ L ∧ 0 < q ∧ 0 < factor ∧
    ∀ (E : Finset CoefficientRgEdge), E.Nonempty → ∃ N₀ : ℕ,
    ∀ {Fam : Weak51.Family} {β x y : ℝ} {hb : β ∈ (Fam.D.slice β).betaRange}
      {hx : (x, y) ∈ Fam.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d),
    let D := T.native
    ‖jetAdaptedMomentumInverse D‖ ≤ I →
    ∀ {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S),
    rgTorusShapeNorm S ≤ H → N₀ ≤ S.scale →
    let Γ := torusFirstStepModePeriodLattice S
    let e := fun i : Fin (Fintype.card E) =>
      selectedPatchFourierCoord ((Fintype.equivFin E).symm i).val.1
    let eQ := fun i => (e i : (ℤ × ℤ) ⧸ Γ)
    let χ := canonicalLegCharacter (G.flavorTwist D)
    let phase (n : ℕ) (α : Fin (n+2) → JetLeg) (i : Fin (n+1)) :=
      (χ (α i.succ)).compAddMonoidHom Γ.subtype
    ∀ (j : ℕ) (K Cp ρ : ℝ) (hρ : 0 < ρ), let s := infraredScale D.shell
    s 0 ≤ sMax → lo ≤ (S.scale : ℝ) * s j → 0 ≤ Cp → κ + c + a * Real.sqrt (Real.sqrt 2) ≤ K →
    SourceRGShellBounds D j K c₁ cΓ (T.shells j) →
    (∀ (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing D (T.shells j)).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K (s j) z ≤ Cp * s j ^ (1 + (l.2.order + m.2.order))) →
    let ζ := T.prescription.normalization j
    ζ ≠ 0 → (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 →
    ∀ (X : CoefficientRgFiniteSource E) (R : NNReal) (U M : ℝ), 0 ≤ M →
    let V := sourceRGSourceFreeInput D T.shells T.prescription T.compensated j
    let field k n := sourceRGSourceFieldDifference D T.shells T.prescription T.compensated T.sourceField k X (n+2)
    let W := planarSourcedJetRowNorm e (field j) 2 (κ+c) ρ (s j)
    let row k : SourcedJetRows Γ := fun n α z =>
      (∏ i, χ (α i) (infraredTorusImageEquiv Γ (z i, 0))) *
        planarSourcedPeriodization Γ (fun _ a i => (χ (a i)).compAddMonoidHom Γ.subtype) (field k) n α z
    ∀ (hκIn : 0 ≤ κ+c) (hv : V.FiniteAt (κ+c) ρ (s j)) (Pwide Pnext : SourcedJetChart Γ),
    sourcedJetChartDecode Γ eQ 2 (κ+c) ρ (s j) Pwide = row j →
    sourcedJetChartDecode Γ eQ 2 κ ρ (s (j+1)) Pnext = row (j+1) →
    (V.normAt (κ+c) ρ (s j)).toReal ≤ U → W ≤ ENNReal.ofReal ((7 / 3 : ℝ) ^ j * M) →
    (c₁ / cg) * U + ((Cp / cg) * factor) * s 0 ^ 2 * M ≤ 1 →
    SourceRGOrdinaryWickWordBudget (sourceRGPairing D T.shells j) (T.runningSourceInput j E) ρ (s j) ζ R →
    let Qwide := G.periodize D hκIn hρ j V hv
    let hs : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    let τ := G.flavorTwist D
    let cov := finiteVolumeJetBBFUnitPairing Γ τ (T.shells j) (s j) (cg * s j)
    let reserved (r : ℕ) := ∑ b ∈ Finset.univ.erase (fun _ : Fin (r+1) => false),
      ∑ dg : Fin (r+1) → Fin (2 * G.modes),
        sourcedBBFReservedColorChartSum Γ τ eQ κ (κ+c) ρ (s j) cg hρ hs ζ cov
          (fun i => (dg i).val) (fun i => if b i then .sourced (Fintype.card E) eQ Pwide else .bulk Qwide)
    ∃ plane : ℕ → SourcedJetChart Γ,
      Summable (fun r => ‖reserved r‖) ∧ Summable (fun r => ‖plane r‖) ∧
      ‖(∑' r, reserved r) - ∑' r, plane r‖ ≤
        L * Real.exp (-q * Real.sqrt ((S.scale : ℝ) * s j)) * ((7 / 3 : ℝ) ^ j * M) ∧
      sourcedJetChartDecode Γ eQ 2 κ ρ (s j / 2)
        (sourcedJetChartAlternating Γ eQ 2 κ ρ (s j / 2) hρ (half_pos hs) (∑' r, plane r)) =
      sourcedJetChartDecode Γ eQ 2 κ ρ (s (j+1)) Pnext := by
  intro cg
  obtain ⟨c, L, q, factor, hc, hcCap, hL, hq, hf, hRun⟩ :=
    runningSource_cappedPlanarOrders_of_pinnedNorm_and_ordinaryWickBudget
      H I lo κ c₁ cΓ a sMax cap hH hI hlo hκ hc₁ hcΓ ha hsMax hcap
  refine ⟨c, L, q, factor, hc, hcCap, hL, hq, hf, ?_⟩
  intro E hE
  let e (i : Fin (Fintype.card E)) :=
    selectedPatchFourierCoord ((Fintype.equivFin E).symm i).val.1
  obtain ⟨N₀, hRun⟩ := hRun (Finset.univ.image e)
  refine ⟨N₀, ?_⟩
  intro Fam β x y hb hx w d T D hInv S G hShape hN Γ e' eQ χ phase j K Cp ρ hρ s hsMax₀
    hStop hCp hRate hShell hPoint ζ hζ hArity X R U M hM V field W row hκIn hv Pwide Pnext
    hPwide hPnext hU hW hSmall hWick Qwide hs τ cov reserved
  let θ := (torusFirstStepOrientationCharacter G.twist)⁻¹
  have hθ (z : ℤ × ℤ) : ‖θ z‖ = 1 := by simp [θ, torusFirstStepOrientationCharacter_norm]
  have hPhase (n : ℕ) (α : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) (γ : Γ) :
      ‖phase n α i γ‖ = 1 :=
    finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p θ hθ (α i.succ).1 γ
  have hcg : 0 < cg := hcΓ.trans_le (le_max_left _ _)
  obtain ⟨hWFin, hActivity⟩ := T.runningSource_stoppedPlanarActivity_of_wideMass X
    (div_nonneg hc₁.le hcg.le) (mul_nonneg (div_nonneg hCp hcg.le) hf.le) hM hSmall j hU hW
  have hScale : s j ≤ sMax := (infraredScale_le_of_le D.shell (Nat.zero_le j)).trans hsMax₀
  have hm : 0 < Fintype.card E := Fintype.card_pos_iff.mpr
    ⟨⟨hE.choose, hE.choose_spec⟩⟩
  have hmem (i : Fin (Fintype.card E)) : e' i ∈ Finset.univ.image e :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hOrders := hRun T hInv S hShape hN G.grid j hScale hStop K Cp hCp hRate
    hShell hPoint θ hθ ρ hρ hζ e' hm hmem X R hWFin hκIn hv hPhase Pwide hPwide hArity
    hActivity hWick
  let plane (r : ℕ) := ∑' dg : Fin (r + 1) → ℕ,
    ∑ b ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      periodizedSourcedBBFColorChartSum Γ e' D j (T.shells j) θ κ ρ cg hρ ζ V (field j)
        (Fintype.card E) dg b
  have hBulk := periodize_eq_periodizedChart G D hκIn hρ j V hv hPhase hs
  have hTie : Qwide = V.periodizedChart Γ phase hPhase (κ+c) ρ (s j) hκIn hρ hs hv := hBulk
  have hReserved : Summable (fun r => ‖reserved r‖) := by
    dsimp only [reserved]
    rw [hTie]
    exact hOrders.1
  refine ⟨plane, hReserved, hOrders.2.1, ?_, ?_⟩
  · have hErr : ‖(∑' r, reserved r) - ∑' r, plane r‖ ≤
        L * Real.exp (-q * Real.sqrt ((S.scale : ℝ) * s j)) * W.toReal := by
      dsimp only [reserved, plane]
      rw [hTie]
      exact hOrders.2.2.1
    exact hErr.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hW)
      (mul_nonneg hL (Real.exp_pos _).le))
  · rw [hPnext]
    funext n α z
    exact hOrders.2.2.2 n α z

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
