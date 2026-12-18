-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointTerminalResponseBound
import all TiltedIsing.Impl.Transfer.LastModeMovingTerminalReadout
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalActiveReadout
import all TiltedIsing.Impl.Transfer.WitnessEndpointConnectedShell
import TiltedIsing.Impl.Transfer.LastModeMovingTerminalConnected
import TiltedIsing.Impl.Transfer.WitnessEndpointMovingTerminalActive
import Mathlib.Tactic

/-! # Anchored marked rows at the actual terminal readout -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped FirstSourceGaussianBanach

/-- A localized endpoint has no volume factor in its summed row bound.
At the scale `N * s ≍ 1`, the Fourier readout turns the row estimates
`q * s ^ (κ - n / 2)` into `O(q * N ^ (-κ))`, uniformly in the
number of modes entering the terminal Gaussian (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
private theorem terminalMarkedRows_le
    (b : ℕ) (H lo hi L κ : ℝ) (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hL : 0 ≤ L) (hκ : 0 ≤ κ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (T : RGTorusShape) (s q : ℝ), rgTorusShapeNorm T ≤ H →
        lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi → 0 ≤ q →
      ∀ (d : ℕ), d ≤ b →
      ∀ (I : Fin d → Type) [∀ k, Fintype (I k)]
        (K : ∀ k, I k → ℂ) (v : ∀ k, I k → Fin (2 * (k.val + 1)) → GeneratorSpace d),
      (∀ k i j, (∑ a, ‖v k i j a‖) ≤ L *
        Real.sqrt ((T.scale : ℝ) / rgTorusVolume T)) →
      (∀ k, (∑ i, ‖K k i‖) ≤ q * s ^ (κ - ((k.val : ℝ) + 1))) →
      ‖∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (v k i)‖ ≤
        B * q * (T.scale : ℝ) ^ (-κ) := by
  obtain ⟨A, hA, hread⟩ := lastMode_terminalReadout_le_of_anchoredRows b H lo hi L hlo hL
  refine ⟨A * (H ^ 2 / 2 / lo ^ 2) * hi ^ κ, by positivity, ?_⟩
  intro T s q hshape hlo' hhi' hq d hd I _ K v hv hK
  let N : ℝ := T.scale
  let V : ℝ := rgTorusVolume T
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hV : 0 < V := by dsimp [V]; exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have hNs : 0 < N * s := hlo.trans_le hlo'
  have hs : 0 < s := pos_of_mul_pos_right hNs hN.le
  let δ := q * s ^ κ / (V * s ^ 2)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hrow (k : Fin d) :
      (∑ i, ‖K k i‖) ≤ V * (1 * δ) * s ^ (1 - (k.val : ℝ)) := by
    refine (hK k).trans_eq ?_
    rw [one_mul, show κ - ((k.val : ℝ) + 1) = κ - 2 + (1 - (k.val : ℝ)) by ring,
      Real.rpow_add hs, Real.rpow_sub hs, Real.rpow_two]
    dsimp [δ]
    field_simp
  have hcap : (V * s ^ 2)⁻¹ ≤ H ^ 2 / 2 / lo ^ 2 := by
    calc
      _ = (N ^ 2 / V) / (N * s) ^ 2 := by field_simp
      _ ≤ H ^ 2 / 2 / lo ^ 2 :=
        div_le_div₀ (by positivity) (witnessLastMode_inverseVolume_le T H hshape)
          (by positivity) (pow_le_pow_left₀ hlo.le hlo' 2)
  have hpower : s ^ κ ≤ hi ^ κ * N ^ (-κ) := by
    calc
      _ = (N * s) ^ κ * N ^ (-κ) := by
        rw [Real.mul_rpow hN.le hs.le, Real.rpow_neg hN.le]
        field_simp [((Real.rpow_pos_of_pos hN κ).ne')]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hNs.le hhi' hκ) (by positivity)
  calc
    _ ≤ A * (1 * δ) := hread T s δ 1 hshape hlo' hhi' hδ zero_le_one d hd I K v hv hrow
    _ = A * (q * s ^ κ * (V * s ^ 2)⁻¹) := by rw [one_mul]; rfl
    _ ≤ A * (q * (hi ^ κ * N ^ (-κ)) * (H ^ 2 / 2 / lo ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hpower hq) hcap (by positivity) (by positivity)) hA
    _ = _ := by dsimp [N]; ring

/-- A dyadic shell bound sums uniformly up to any stopping index. -/
private theorem markedScalarSum_le (J : ℕ) (q C₀ C₁ : ℝ) (hq : 0 ≤ q) (hC₁ : 0 ≤ C₁)
    (a : ℂ) (u : ℕ → ℂ) (ha : ‖a‖ ≤ C₀ * q)
    (hu : ∀ j < J, ‖u j‖ ≤ C₁ * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j)) :
    ‖a + ∑ j ∈ Finset.range J, u j‖ ≤
      (C₀ + C₁ * (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹) * q := by
  let r := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := by
    dsimp only [r]
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hsum : ∑ j ∈ Finset.range J, r ^ j ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr hr₁]
    exact (summable_geometric_of_lt_one hr hr₁).sum_le_tsum _ (fun j _ => pow_nonneg hr j)
  calc
    _ ≤ ‖a‖ + ∑ j ∈ Finset.range J, ‖u j‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ C₀ * q + ∑ j ∈ Finset.range J, C₁ * q * r ^ j := by
      apply add_le_add ha (Finset.sum_le_sum fun j hj => ?_)
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      exact hu j (Finset.mem_range.mp hj)
    _ ≤ C₀ * q + C₁ * q * (1 - r)⁻¹ := by
      rw [← Finset.mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hsum (mul_nonneg hC₁ hq)) _
    _ = _ := by dsimp only [r]; ring

set_option backward.isDefEq.respectTransparency false in
/-- The actual affine pencil has the same terminal vacuum and unmarked
polynomial as the zero-source chart. The anchored rows bound the marked
response on the active discarded modes and both selected modes. The
accumulated shell scalar contributes to the constant term, and the centered
response has only degrees two and four (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_markedTerminal_of_stoppedRows
    (b : ℕ) (B H lo hi L κ : ℝ) (hB : 0 ≤ B) (hlo : 0 < lo)
    (hhi : 0 ≤ hi) (hL : 0 ≤ L) (hκ : 0 ≤ κ) :
    ∃ η D : ℝ, 0 < η ∧ 0 ≤ D ∧
      ∀ (T : RGTorusShape) (s q C₀ C₁ : ℝ), rgTorusShapeNorm T ≤ H →
        lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi → 0 ≤ q → 0 ≤ C₁ →
      ∀ {d m : ℕ}, m ≤ b → ∀ (e : Fin (m + 2) ↪ Fin d)
        (v : Fin d → ℂ) (active : Finset (Fin d))
        (c : ℂ) (g : Fin m → ℂ) (Y : Algebra d),
        (∀ i, i ∉ Set.range (e ∘ Fin.castAdd 2) → v i = 0) →
        (∀ i, i ∉ active → v i = 0) →
        (∀ i, ‖g i‖ ≤ B) →
        (∀ i, c ^ 2 * g i = v (e (Fin.castAdd 2 i))) →
        (∀ i : Fin 2, e (Fin.natAdd m i) ∈ active) →
        IsNilpotent Y →
      ∀ (bareCov : Matrix (Fin d) (Fin d) ℂ)
        (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
        (f : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
        (A : ℕ → Algebra d) (X Qgrid : Algebra d) (J : ℕ) (vacuum : ℂ),
      GrassmannEven X → GrassmannEven Qgrid →
      let bare := finiteVolumeShellMoment bareCov LinearMap.id LinearMap.id
      let Z₀ := bare X
      let Q₀ := Ring.inverse Z₀ * bare (X * Qgrid)
      let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f A Z₀
      let unmarked := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A Z₀ J
      let marked t := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A
        (bare (X * (1 + t • Qgrid))) J
      let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id) f A Z₀ Q₀
      let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
      let read := ExteriorAlgebra.map ((diracScalarGeneratorMap c id id).comp
        (lastModeGridRestriction e))
      let increment j := grassmannScalarPart d (witnessEndpointGaussianStep (C j)
        (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (f j)))
        (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (f j))
          (Z j * IsNilpotent.exp (A j))) (R j))
      IsUnit Z₀ →
      (∀ j ≤ J, GrassmannEven (Z j)) →
      (∀ j < J, IsNilpotent (A j) ∧ GrassmannEven (A j) ∧
        IsUnit (finiteVolumeShellMoment (C j) LinearMap.id (f j) (Z j * IsNilpotent.exp (A j)))) →
      E unmarked = Complex.exp vacuum • E (IsNilpotent.exp Y) →
      ‖read Y‖ < η → ‖grassmannScalarPart d Q₀‖ ≤ C₀ * q →
      (∀ j < J, ‖increment j‖ ≤ C₁ * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j)) →
      ∀ (I : Fin (m + 2) → Type) [∀ k, Fintype (I k)]
        (K : ∀ k, I k → ℂ) (w : ∀ k, I k → Fin (2 * (k.val + 1)) → GeneratorSpace (m + 2)),
      read (E (R J)) = ∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (w k i) →
      (∀ k i j, (∑ a, ‖w k i j a‖) ≤ L *
        Real.sqrt ((T.scale : ℝ) / rgTorusVolume T)) →
      (∀ k, (∑ i, ‖K k i‖) ≤ q * s ^ (κ - ((k.val : ℝ) + 1))) →
      let terminal := finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id
        (c • lastModeGridRestriction (e ∘ Fin.natAdd m))
      ∃ a : ℂ, ∃ W : Algebra 2,
        (∀ t : ℂ, terminal (marked t) =
          Complex.exp vacuum • (terminal (IsNilpotent.exp Y) * (1 + t • (a • 1 + W)))) ∧
        ‖a‖ ≤ (C₀ + C₁ * (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ + D) * q ∧
        witnessLastModeAlgebraMass W ≤ D * q * (T.scale : ℝ) ^ (-κ) ∧
        ∀ U : Finset (Fin 4), (monomialBasis 2).coord U W ≠ 0 → U.card = 2 ∨ U.card = 4 := by
  obtain ⟨D₀, hD₀, hrows⟩ := terminalMarkedRows_le (b + 2) H lo hi L κ hlo hhi hL hκ
  obtain ⟨η₁, D₁, hη₁, hD₁, hresponse⟩ := witnessEndpoint_terminalChartResponse_le_of_rescaledEndpoint b B hB
  obtain ⟨η₂, _, hη₂, _, hconnected⟩ := lastMode_terminalSelectedConnected_le b B hB
  refine ⟨min η₁ η₂, D₁ * D₀, lt_min hη₁ hη₂, mul_nonneg hD₁.le hD₀, ?_⟩
  intro T s q C₀ C₁ hshape hstop htop hq hC₁ d m hm e v active c g Y hv hvactive hg hgscale
    hselected hY bareCov C f A X Qgrid J vacuum hX hQ bare Z₀ Q₀ Z unmarked marked R E read increment
    hbare hZ hA hchart hsmall hinitial hincrement I _ K w hrepr hfield hmass terminal
  have hN : (1 : ℝ) ≤ T.scale := by exact_mod_cast T.scale.pos
  have hendpoint : ‖read (E (R J))‖ ≤ D₀ * q * (T.scale : ℝ) ^ (-κ) := by
    rw [hrepr]
    exact hrows T s q hshape hstop htop hq (m + 2) (Nat.add_le_add_right hm 2) I K w hfield hmass
  let ψ := c • lastModeGridRestriction (e ∘ (Fin.natAdd m : Fin 2 → Fin (m + 2)))
  have hψ : ψ.comp (finiteVolumeActiveModeProjection active) = ψ := by
    dsimp only [ψ]
    rw [LinearMap.smul_comp]
    exact congrArg (c • ·) (gridRestriction_comp_active (e ∘ Fin.natAdd m) active hselected)
  have hreadExp : read (IsNilpotent.exp Y) = NormedSpace.exp (read Y) := by
    rw [IsNilpotent.map_exp hY]
    exact (endpoint_exp_eq_nilpotent_exp _ (hY.map read)).symm
  have hvac : grassmannScalarPart 2 (terminal (IsNilpotent.exp Y)) ≠ 0 := by
    have h := lastMode_terminalSelectedMoment_rescale e v hv c g hgscale (IsNilpotent.exp Y)
    change terminal (IsNilpotent.exp Y) = _ at h
    rw [h, hreadExp]
    exact (hconnected m hm g hg (read Y) (hsmall.trans_le (min_le_right _ _))).1
  obtain ⟨_, heq, hdegree⟩ := witnessEndpoint_markedTerminal_eq_of_activeChartVacuum
    bareCov C f A X Qgrid J active v ψ hvactive hψ hX hQ Y vacuum hbare hZ hA hchart hvac
  have hscalar : ‖grassmannScalarPart d
      (witnessEndpointShellHistory C (fun _ => LinearMap.id) f A Z₀ Q₀ J)‖ ≤
      (C₀ + C₁ * (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹) * q := by
    obtain ⟨hhistory, hcenter⟩ := witnessEndpoint_actualHistory_eq_scalarShells_of_units
      C (fun _ => LinearMap.id) f A Z₀ Q₀ J (fun j hj => (hA j hj).2.2)
    have hcenter' : grassmannScalarPart d (R J) = 0 := hcenter
    have hone : grassmannScalarPart d (1 : Algebra d) = 1 := by
      rw [grassmannScalarPart_eq_augmentation]
      exact map_one (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)
    rw [hhistory, map_add, hcenter', zero_add, map_smul, hone, smul_eq_mul, mul_one]
    exact markedScalarSum_le J q C₀ C₁ hq hC₁ _ increment hinitial hincrement
  obtain ⟨hscalarBound, hresidual⟩ :=
    (hresponse hm e v active c g Y hv hvactive hg hgscale hselected hY C f A Z₀ Q₀ J
      (hsmall.trans_le (min_le_left _ _))).2 q T.scale κ _ D₀ hq hN hκ hD₀ hscalar hendpoint
  exact ⟨_, _, heq, hscalarBound, hresidual, hdegree⟩

end TiltedIsing.Impl.Transfer
