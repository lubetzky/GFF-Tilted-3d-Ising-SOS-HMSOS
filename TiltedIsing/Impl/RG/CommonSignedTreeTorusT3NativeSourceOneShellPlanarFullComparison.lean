-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedConnectedSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarConnectedTail
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridWindingFields
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import Mathlib.Tactic

/-! # The retained torus contraction against the complete planar series -/

public section

namespace TiltedIsing.Impl.RG

open Classical Transfer

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The physical one-shell difference with the omitted planar degrees included.
A common parent-line budget serves both series and the omitted degrees. -/
theorem sourceRGShellBounds_physicalMixedConnectedSeries_sub_fullPlanar_norm_le_of_pinnedNorm_uniform
    (H I lo κ c₁ cΓ a s₀ : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) (hs₀ : 0 < s₀) :
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ L c factor rate : ℝ, 0 < L ∧ 0 < c ∧ 0 < factor ∧ 0 < rate ∧
      ∀ sites : Finset (ℤ × ℤ), ∃ N₀ : ℕ,
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ (T.scale : ℕ) →
      ∀ {nd : ℕ}, (Fin nd ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) →
      ∀ (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ),
      let s := infraredScale D.shell k
      let Γ := torusFirstStepModePeriodLattice T
      s ≤ s₀ → lo ≤ (T.scale : ℝ) * s → SourceRGShellBounds D k (κ + c) c₁ cΓ g →
      ∀ (Krate Cp : ℝ), 0 ≤ Cp → κ + c + a * Real.sqrt (Real.sqrt 2) ≤ Krate →
      SourceRGShellBounds D k Krate c₁ cΓ g →
      (∀ (l m : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight Krate s z ≤ Cp * s ^ (1 + (l.2.order + m.2.order))) →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ (ρ : ℝ) (hρ : 0 < ρ) (ζ : ℂ), ζ ≠ 0 →
      ∀ {m : ℕ} (e : Fin m → ℤ × ℤ) (hm : 0 < m) (he : ∀ j, e j ∈ sites)
        (V : JetKernel D.shell.p) (F : PlanarSourcedJetRows),
      planarSourcedJetRowNorm e F 2 (κ + c) ρ s < ⊤ →
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let χ (a : JetLeg) := if a.1.val % 2 = 0 then
        (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
      let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
        (χ (a j.succ)).compAddMonoidHom Γ.subtype
      ∀ (hκIn : 0 ≤ κ + c) (hV : V.FiniteAt (κ + c) ρ s)
        (hphase : ∀ n a j γ, ‖phase n a j γ‖ = 1) (v : SourcedJetChart Γ),
      sourcedJetChartDecode Γ (fun j => (e j : Q[Γ])) 2 (κ + c) ρ s v =
        (fun n a x => (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
          planarSourcedPeriodization Γ (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype)
            F n a x) →
      let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      let U := V.periodizedChart Γ phase hphase (κ + c) ρ s hκIn hρ hs hV
      let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
      let A := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
      let B := (5 / 4 : ℝ) * (Real.sqrt cg / ρ)
      let wR := max (250 * (L * c₁ / cg)) 2 *
        Real.exp (-c * Real.sqrt (s * ((4 * H)⁻¹ * (T.scale : ℝ) / (4 * Real.sqrt 2))))
      let wS := Real.exp (-(c * Real.sqrt (s * ((T.scale : ℝ) / (8 * H)))))
      let P := s ^ 2 * ((Cp / cg) * factor)
      let Λ := c₁ / cg
      A + 4 * B ≤ 1 →
      let bulkMass := (V.normAt (κ + c) ρ s).toReal
      let sourceMass := (planarSourcedJetRowNorm e F 2 (κ + c) ρ s).toReal
      Λ * bulkMass + P * sourceMass ≤ 1 →
      let torus (r : ℕ) := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        ∑ d : Fin (r + 1) → Fin (2 * nd),
          sourcedBBFReservedColorChartSum Γ τ (fun j => (e j : Q[Γ])) κ (κ + c) ρ s cg hρ hs ζ J
            (fun i => (d i).val) (fun i => if a i then .sourced m (fun j => (e j : Q[Γ])) v else .bulk U)
      let plane (r : ℕ) := ∑' d : Fin (r + 1) → ℕ,
        ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
          periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m d a
      let error := 6 * ((wR + wS) + Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s))) * sourceMass
      let carry := sourcedJetHalfCarry Γ (fun j => (e j : Q[Γ])) 2 κ ρ s hκ.le hρ hs
      Summable (fun r => ‖torus r‖) ∧ Summable (fun r => ‖plane r‖) ∧
        ‖(∑' r, torus r) - ∑' r, plane r‖ ≤ error ∧
        ∀ C D : SourcedJetChart Γ,
          ‖((∑' r, torus r) - carry C) - ((∑' r, plane r) - carry D)‖ ≤ error + 2 * ‖C - D‖ := by
  intro cg
  obtain ⟨L, c, fR, hL, hc, hfR, hRetained⟩ :=
    sourceRGShellBounds_physicalMixedConnectedSeries_sub_norm_le_of_pinnedNorm_uniform H I lo κ c₁ cΓ a
      hH hI hlo hκ hc₁ hcΓ ha
  obtain ⟨fP, hfP, hPointBudget⟩ := windingImagePoint_uniform hH hlo ha
  obtain ⟨rate, hRate, hTail⟩ := periodizedSourcedBBFConnected_tail_le_of_point H s₀
    (zero_lt_one.trans_le hH) hs₀
  refine ⟨L, c, max fR fP, rate, hL, hc, hfR.trans_le (le_max_left _ _), hRate, ?_⟩
  intro sites
  obtain ⟨N₀, hRetained⟩ := hRetained sites
  refine ⟨N₀, ?_⟩
  intro D hD T hT hN nd grid k g s Γ hs₀' hstop hg Krate Cp hCp hK hShell hPoint θ hθ ρ hρ ζ hζ
    m e hm he V F hF τ χ phase hκIn hV hphase v hv hs U J A B wR wS P Λ hAB bulkMass sourceMass hsmall torus plane error carry
  have hcost : cΓ ≤ cg := le_max_left _ _
  have hcg := hcΓ.trans_le hcost
  have hsource : 0 ≤ sourceMass := ENNReal.toReal_nonneg
  have hBudget {f : ℝ} (hf : f ≤ max fR fP) :
      Λ * bulkMass + s ^ 2 * ((Cp / cg) * f) * sourceMass ≤ 1 := by
    apply le_trans _ hsmall
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hf (div_nonneg hCp hcg.le)) (sq_nonneg s)) hsource)
  have hRet := @hRetained D hD T hT hN k g hstop hg Krate Cp hCp hK hShell hPoint
    θ hθ ρ hρ ζ hζ m (2 * nd) e hm he V F hF hκIn hV hphase v hv hAB (hBudget (le_max_left _ _))
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  obtain ⟨_, _, _, hPlanarPoint, _⟩ := hPointBudget T hT D k hCp g hShell hPoint hstop
    τ hτ cg hcg κ c hκ.le hc.le hK
  let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
  have hG (l b : JetLeg × (ℤ × ℤ)) : G l b = G (l.1, l.2 - b.2) (b.1, 0) := by
    simp only [G, finiteVolumeBBFLiftedUnitPairing, sub_zero]
  have hPoint' (l b : JetLeg × (ℤ × ℤ)) :
      ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ (Cp / cg) * fP := by
    rw [hG]
    exact hPlanarPoint l.1 b.1 (l.2 - b.2)
  obtain ⟨_, hFull, hTailSum, hTailNorm⟩ := hTail T hT grid D k g hs₀' θ hθ
    κ c ρ cg c₁ cΓ ((Cp / cg) * fP) hκ.le hc.le hρ hcg hc₁.le hcost
    (mul_nonneg (div_nonneg hCp hcg.le) hfP.le) hg ζ hζ e hm V F hV hF hPoint' hAB (hBudget (le_max_right _ _))
  let p (r : ℕ) := ∑ d : Fin (r + 1) → Fin (2 * nd),
    ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m (fun i => (d i).val) a
  have heq (r : ℕ) : torus r - p r =
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false), ∑ d : Fin (r + 1) → Fin (2 * nd),
        (sourcedBBFReservedColorChartSum Γ τ (fun j => (e j : Q[Γ])) κ (κ + c) ρ s cg hρ hs ζ J
          (fun i => (d i).val) (fun i => if a i then .sourced m (fun j => (e j : Q[Γ])) v else .bulk U) -
          periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m (fun i => (d i).val) a) := by
    dsimp only [torus, p]
    simp only [Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm
  have hTP : Summable (fun r => ‖torus r - p r‖) := by simpa only [heq] using hRet.1
  have hP : Summable (fun r => ‖p r‖) := (hTailSum.add hFull).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun r => by simpa only [sub_add_cancel] using
      (norm_add_le (p r - plane r) (plane r))
  have hTorus : Summable (fun r => ‖torus r‖) := (hTP.add hP).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun r => by simpa only [sub_add_cancel] using
      (norm_add_le (torus r - p r) (p r))
  have hb : ‖(∑' r, torus r) - ∑' r, p r‖ ≤ 6 * (wR + wS) * sourceMass := by
    rw [← hTorus.of_norm.tsum_sub hP.of_norm]
    simpa only [heq] using hRet.2
  have hConnected : ‖(∑' r, torus r) - ∑' r, plane r‖ ≤ error := by
    calc
      _ = ‖((∑' r, torus r) - ∑' r, p r) + ((∑' r, p r) - ∑' r, plane r)‖ := by
        congr 1
        abel
      _ ≤ ‖(∑' r, torus r) - ∑' r, p r‖ + ‖(∑' r, p r) - ∑' r, plane r‖ := norm_add_le _ _
      _ ≤ _ := (add_le_add hb hTailNorm).trans_eq (by dsimp only [error]; ring)
  refine ⟨hTorus, hFull, hConnected, fun C D => ?_⟩
  rw [show ((∑' r, torus r) - carry C) - ((∑' r, plane r) - carry D) =
    ((∑' r, torus r) - ∑' r, plane r) - (carry C - carry D) by abel]
  exact (norm_sub_le _ _).trans (add_le_add hConnected
    (sourcedJetHalfCarry_sub_norm_le Γ (fun j => (e j : Q[Γ])) κ ρ s hκ.le hρ hs C D))

end TiltedIsing.Impl.RG
