-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedAllocation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedConnectedSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedPlanarMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedColorSum
import Mathlib.Tactic

/-! # The physical comparison of the retained connected chart series -/

public section

namespace TiltedIsing.Impl.RG

open Classical TiltedIsing.Impl.Transfer

local notation "Q[" Γ "]" => ((ℤ × ℤ) ⧸ Γ)

/-- Compare the entire retained connected series, including the unary
order. The absolute bound uses the planar source norm and one pair of
finite-size weights for every order. -/
theorem sourceRGShellBounds_physicalMixedConnectedSeries_sub_norm_le_of_pinnedNorm_uniform
    (H I lo κ c₁ cΓ a : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) :
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ L c factor : ℝ, 0 < L ∧ 0 < c ∧ 0 < factor ∧
      ∀ sites : Finset (ℤ × ℤ), ∃ N₀ : ℕ,
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ (T.scale : ℕ) →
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
      ∀ (ρ : ℝ) (hρ : 0 < ρ) (ζ : ℂ), ζ ≠ 0 →
      ∀ {m cap : ℕ} (e : Fin m → ℤ × ℤ) (hm : 0 < m) (he : ∀ j, e j ∈ sites)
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
      let M := fun j => ∑ b, sourcedMixedPlanarColorMass e V F (κ + c) ρ s j b
      let M₀ := fun j => ∑ b, sourcedMixedPlanarColorMass (Fin.elim0 : Fin 0 → ℤ × ℤ)
        V F (κ + c) ρ s j b
      A + 4 * B ≤ 1 →
      let bulkMass := (V.normAt (κ + c) ρ s).toReal
      let sourceMass := (planarSourcedJetRowNorm e F 2 (κ + c) ρ s).toReal
      Λ * bulkMass + P * sourceMass ≤ 1 →
      let difference (r : ℕ) := (∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
          ∑ d : Fin (r + 1) → Fin cap,
            (sourcedBBFReservedColorChartSum Γ τ (fun j => (e j : Q[Γ])) κ (κ + c) ρ s cg hρ hs ζ J
              (fun i => (d i).val) (fun i => if a i then .sourced m (fun j => (e j : Q[Γ])) v else .bulk U) -
            periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m (fun i => (d i).val) a))
      Summable (fun r => ‖difference r‖) ∧
        ‖∑' r, difference r‖ ≤ 6 * (wR + wS) * sourceMass := by
  intro cg
  obtain ⟨L, c, factor, hL, hc, hFactor, hbound⟩ :=
    sourceRGShellBounds_physicalMixedAllocation_sub_norm_le_of_pinnedNorm_uniform H I lo κ c₁ cΓ a
      hH hI hlo hκ hc₁ hcΓ ha
  refine ⟨L, c, factor, hL, hc, hFactor, ?_⟩
  intro sites
  obtain ⟨N₀, hbound⟩ := hbound sites
  refine ⟨N₀, ?_⟩
  intro D hD T hT hN k g s Γ hstop hg Krate Cp hCp hRate hShell hPoint θ hθ ρ hρ ζ hζ m cap e hm he V F hF
    τ χ phase hκIn hV hphase v hv hs U J A B wR wS P Λ M M₀ hAB bulkMass sourceMass hsmall difference
  have hcg : 0 < cg := hcΓ.trans_le (le_max_left _ _)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hw : 0 < wR + wS :=
    add_pos (mul_pos (zero_lt_two.trans_le (le_max_right _ _)) (Real.exp_pos _)) (Real.exp_pos _)
  have hBulk : (∑ j : Fin cap, M₀ j.val) ≤ bulkMass :=
    sourcedMixedPlanarColorMass_bulk_cap_le V F (κ + c) ρ s hρ hs hV cap
  have hSource : (∑ j : Fin cap, M j.val) ≤ sourceMass :=
    sourcedMixedPlanarColorMass_sourced_cap_le e hm.ne' V F (κ + c) ρ s hρ hs hV hF cap
  have hCapped : Λ * (∑ j : Fin cap, M₀ j.val) + P * (∑ j : Fin cap, M j.val) ≤ 1 :=
    (add_le_add (mul_le_mul_of_nonneg_left hBulk hΛ) (mul_le_mul_of_nonneg_left hSource hP)).trans hsmall
  let f (r : ℕ) (d : Fin (r + 1) → Fin cap) (a : Fin (r + 1) → Bool) :=
    sourcedBBFReservedColorChartSum Γ τ (fun j => (e j : Q[Γ])) κ (κ + c) ρ s cg hρ hs ζ J
      (fun i => (d i).val) (fun i => if a i then .sourced m (fun j => (e j : Q[Γ])) v else .bulk U) -
    periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m (fun i => (d i).val) a
  obtain ⟨hSum, hLe⟩ := sourcedMixedPinned_connected_series_le_of_selected A B Λ P (wR + wS)
    (by dsimp only [A]; positivity) (by dsimp only [B]; positivity) hΛ hP hw hAB
    (fun j => M₀ j.val) (fun j => M j.val)
    (fun _ => Finset.sum_nonneg fun _ _ => sourcedMixedPlanarColorMass_nonneg ..)
    (fun _ => Finset.sum_nonneg fun _ _ => sourcedMixedPlanarColorMass_nonneg ..) hCapped f (by
      intro r d b root hroot
      exact hbound D hD T hT hN k g hstop hg Krate Cp hCp hRate hShell hPoint θ hθ
        ρ hρ ζ hζ e hm he V F hF hκIn hV hphase v hv d b root hroot)
  exact ⟨hSum, (norm_tsum_le_tsum_norm hSum).trans
    (hLe.trans (mul_le_mul_of_nonneg_left hSource (by positivity)))⟩

end TiltedIsing.Impl.RG
