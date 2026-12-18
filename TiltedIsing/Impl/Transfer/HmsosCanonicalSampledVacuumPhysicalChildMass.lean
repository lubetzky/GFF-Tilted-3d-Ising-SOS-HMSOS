-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCountedOrders
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumMarkedMass
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedInputWords
import all TiltedIsing.Impl.Transfer.WitnessLastModeVacuumChartColours
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import Mathlib.Tactic

/-! # Relative ordinary mass and absolute source mass in the vacuum count -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary colour coefficient is the rescaled chart input with
its full word factorial; the origin normalization cancels the torus
volume in the measured site coefficient (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumColourChild_ordinary_eq_rescaled
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d : ℕ} (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (K : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (k : Fin d) (b : Fin (2 * (k.val + 1)) → Bool)
    (y : Fin (2 * (k.val + 1)) → JetLeg × Q[Γ]) :
    let c w := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K (false, w)
    hmsosSampledShell_vacuumColourChild Γ ρ s k b c y =
      (((2 * k.val + 2).factorial : ℂ)⁻¹) *
        finiteVolumeBBFRescaledInput Γ τ κ s U (2 * k.val) b
          (fun j => (y j).1) (fun j => (y j).2) := by
  classical
  intro c
  let a := hmsosSampledShell_evenOrdinaryDegree d k
  let l := 2 * k.val
  let e := finCongr (hmsosSampledShell_evenOrdinaryDegree_length k)
  let z : Fin (l + 2) → JetLeg × Q[Γ] := y ∘ e.symm
  have hz : z = y := rfl
  let coord := finiteVolumeBBFSiteWordCoordinates Γ l
  let j : FiniteVolumeBBFSiteWordIndex Γ d := ⟨a.val, coord.symm z⟩
  have hcoord : coord j.2 = y := (coord.apply_symm_apply z).trans hz
  let α (j : Fin (l + 2)) := (y j).1
  let x (j : Fin (l + 2)) := (y j).2
  let actual (j : Fin (l + 2)) := decide ((α j).1.val % 2 = 0)
  have hcoef : c ⟨k, y⟩ = ((l + 2).factorial : ℂ)⁻¹ *
      finiteVolumeBBFPhysicalInput Γ τ κ ρ s U l actual α x := by
    have h := finiteVolumeBBFSiteWordCoefficient_eq_physicalInput Γ τ κ ρ s U j
    change c ⟨k, y⟩ = ((l + 2).factorial : ℂ)⁻¹ *
      finiteVolumeBBFPhysicalInput Γ τ κ ρ s U l (fun t => decide (((coord j.2 t).1).1.val % 2 = 0))
        (fun t => (coord j.2 t).1) (fun t => (coord j.2 t).2) at h
    rw [hcoord] at h
    exact h
  let mask := ∀ t, decide ((y t).1.1.val % 2 = 0) = b t
  have hmask : jetKernelOneStepWordColorMask b α ↔ mask := by
    rw [jetKernelOneStepWordColorMask_iff]
    exact ⟨fun h j => congrFun h j, fun h => funext h⟩
  by_cases hb : mask
  · have he : actual = b := funext hb
    unfold hmsosSampledShell_vacuumColourChild
    change (if mask then (hmsosSampledFiniteMixedWeight Γ s ρ ⟨k, y⟩ : ℂ) * c ⟨k, y⟩ else 0) = _
    rw [ite_eq_left hb, hcoef, he,
      finiteVolumeBBFRescaledInput_eq_scaled_physical Γ τ κ ρ s hρ hs U l (even_two_mul (k.val + 1))
        b α x]
    simp only [hmsosSampledFiniteMixedWeight, Complex.ofReal_mul, Complex.ofReal_pow, l, α,
      Nat.mul_add, Nat.mul_one]
    ac_rfl
  · unfold hmsosSampledShell_vacuumColourChild
    change (if mask then _ else (0 : ℂ)) =
      ((l + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFRescaledInput Γ τ κ s U l b α x
    rw [ite_eq_right hb, finiteVolumeBBFRescaledInput, ite_eq_right (fun h => hb (hmask.mp h)), mul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The full finite ordinary colour sum is bounded by the corrected
incoming chart norm. The site-origin normalization produces no
quotient cardinality factor in this relative mass. -/
theorem hmsosSampledShell_vacuumOrdinaryChildMass_sum_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    {d : ℕ} (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
    let c w := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K (false, w)
    (∑ k : Fin d, ∑ b, hmsosSampledShell_vacuumChildMass Γ κ s false 0
      (hmsosSampledShell_vacuumColourChild Γ ρ s k b c)) ≤ ‖U‖ := by
  classical
  intro c
  have hMass (k : Fin d) (b : Fin (2 * (k.val + 1)) → Bool) :
      hmsosSampledShell_vacuumChildMass Γ κ s false 0
        (hmsosSampledShell_vacuumColourChild Γ ρ s k b c) =
      finiteVolumeJetChartColorMass Γ U (2 * k.val) b := by
    unfold hmsosSampledShell_vacuumChildMass
    simp only [Bool.false_eq_true, ite_false, add_zero]
    simp only [hmsosSampledShell_vacuumColourChild_ordinary_eq_rescaled Γ τ κ ρ s hρ hs U K, c]
    rw [Finset.mul_sum]
    have h := chartVacuumRow_pinned_mass Γ τ hτ κ s hs U (2 * k.val) b
      (2 * k.val + 2) rfl 0
    rw [tsum_fintype] at h
    simp only [finCongr_refl, Equiv.refl_symm, Equiv.refl_apply, mul_assoc] at h
    convert h using 1
  simp only [hMass]
  have hColor (k : Fin d) :
      (∑ b : Fin (2 * (k.val + 1)) → Bool, finiteVolumeJetChartColorMass Γ U (2 * k.val) b) =
        finiteVolumeJetChartDegreeMass Γ U (2 * k.val) :=
    finiteVolumeJetChartColorMass_sum Γ U (2 * k.val)
  simp only [hColor]
  let e : Fin d ↪ ℕ := ⟨fun k => 2 * k.val, fun a b h => Fin.ext (by
    change 2 * a.val = 2 * b.val at h
    omega)⟩
  obtain ⟨hS, hEq⟩ := finiteVolumeJetChartDegreeMass_tsum Γ U
  change (∑ k : Fin d, finiteVolumeJetChartDegreeMass Γ U (e k)) ≤ ‖U‖
  rw [← Finset.sum_map Finset.univ e, ← hEq]
  exact hS.sum_le_tsum _ (fun j _ => finiteVolumeJetChartDegreeMass_nonneg Γ U j)

set_option backward.isDefEq.respectTransparency false in
/-- Summing the marked child profiles gives the full absolute
engineering mass of the same incoming word. Neither the origin nor
its relative coordinate chart changes this mass. -/
theorem hmsosSampledShell_vacuumMarkedChildMass_sum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {d : ℕ} (κ ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
    (∑ k : Fin d, ∑ b, hmsosSampledShell_vacuumChildMass Γ κ s true 0
      (hmsosSampledShell_vacuumColourChild Γ ρ s k b K)) =
      ∑ q, hmsosSampledFiniteMixed_spatialWeight Γ κ ρ s q * ‖K q‖ := by
  classical
  change _ = ∑ q : Sigma (fun k : Fin d => Fin (2 * (k.val + 1)) → JetLeg × Q[Γ]),
    hmsosSampledFiniteMixed_spatialWeight Γ κ ρ s q * ‖K q‖
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  have h := hmsosSampledShell_vacuumMarkedMass_sum_colours Γ k κ ρ s hρ hs K 0
  dsimp only at h
  refine (Finset.sum_congr rfl fun b _ => ?_).trans h
  unfold hmsosSampledShell_vacuumChildMass hmsosSampledShell_vacuumColourChild
  simp only [ite_true, one_mul]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => ?_
  have hp :
      (∀ j, decide ((y.val j).1.1.val % 2 = 0) = b j) ↔
        jetKernelOneStepWordColorMask b (fun j => (y.val j).1) := by
    rw [jetKernelOneStepWordColorMask_iff]
    exact ⟨fun h => funext h, fun h j => congrFun h j⟩
  simp only [hp]

set_option backward.isDefEq.respectTransparency false in
/-- The shell vacuum orders converge once the mixed history has the
small absolute engineering mass at this shell. The ordinary mass
uses the same corrected chart as the measured recursion
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gridVacuumOrders_of_markedInputMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ) (G : HmsosCanonicalSampledShells d) (j : ℕ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hg : ∀ i, G.eigenvalue j i = g (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    {κ ρ s c Λ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < c) (hΛ : 0 ≤ Λ)
    (hReserve : 4 * ((5 / 4) * Real.sqrt c / ρ) ≤ 1)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A B : JetLeg × Q[Γ] → H) :
    let u := finiteVolumeJetBBFUnitPairing Γ τ g s (c * s)
    (∀ l m, u l m = ⟪A l, B m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    (∀ l m t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ) →
    (∀ l m, s ^ 2 * (∑ t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ) →
    Λ * (‖U‖ + ∑ q, hmsosSampledFiniteMixed_spatialWeight Γ κ ρ s q * ‖K q‖) ≤ 1 →
    let row := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s U
    Summable (fun r => ‖row 0 r‖) →
    Summable (fun r => ‖row K r‖) ∧ Summable (fun r => ‖row 0 r‖) := by
  classical
  intro u hGram hA hB hp hm hsmall row hzero
  apply hmsosSampledShell_gridVacuumOrders_of_colourMass Γ τ hτ grid site G j g hg
    hκ hρ hs hc hΛ hReserve U hU K A B hGram hA hB hp hm _ hzero
  let C (a : Bool) (k : Fin d) (b : Fin (2 * (k.val + 1)) → Bool) :=
    hmsosSampledShell_vacuumColourChild Γ ρ s k b (fun w =>
      hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K (a, w))
  change Λ * (∑ a : Bool, ∑ k, ∑ b, hmsosSampledShell_vacuumChildMass Γ κ s a 0 (C a k b)) ≤ 1
  have hb : (fun k b => C true k b) =
      fun k b => hmsosSampledShell_vacuumColourChild Γ ρ s k b K := by
    funext k b
    change hmsosSampledShell_vacuumColourChild Γ ρ s k b
      (fun w => hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K (true, w)) =
      hmsosSampledShell_vacuumColourChild Γ ρ s k b K
    simp only [hmsosSampledShell_completeInputCoefficient, ite_true]
  have hMarked :
      (∑ k : Fin d, ∑ b, hmsosSampledShell_vacuumChildMass Γ κ s true 0 (C true k b)) =
        ∑ q, hmsosSampledFiniteMixed_spatialWeight Γ κ ρ s q * ‖K q‖ := by
    have hb' (k : Fin d) (b : Fin (2 * (k.val + 1)) → Bool) := congrFun (congrFun hb k) b
    simp only [hb']
    exact hmsosSampledShell_vacuumMarkedChildMass_sum Γ κ ρ s hρ.le hs.le K
  have hOrdinary := hmsosSampledShell_vacuumOrdinaryChildMass_sum_le Γ τ hτ κ ρ s hρ hs U K
  rw [Fintype.sum_bool, hMarked]
  let X := ∑ q, hmsosSampledFiniteMixed_spatialWeight Γ κ ρ s q * ‖K q‖
  calc
    _ ≤ Λ * (X + ‖U‖) := mul_le_mul_of_nonneg_left (add_le_add (le_refl X) hOrdinary) hΛ
    _ = Λ * (‖U‖ + X) := congrArg (Λ * ·) (add_comm _ _)
    _ ≤ 1 := hsmall

end TiltedIsing.Impl.Transfer
