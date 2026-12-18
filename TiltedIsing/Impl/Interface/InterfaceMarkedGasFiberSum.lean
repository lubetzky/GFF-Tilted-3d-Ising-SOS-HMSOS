-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionFactor
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPrimitivePositive

/-! # Grouping an absolutely summable family by its pattern image -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- An absolutely summable real series can be summed over the fibers of any map. -/
theorem interfaceGas_tsum_fibers {α β : Type} (f : α → ℝ) (p : α → β)
    (hs : Summable f) :
    (∑' x, f x) = ∑' y, ∑' x : {x // p x = y}, f x.1 := by
  let e := Equiv.sigmaFiberEquiv p
  have h : Summable (fun z : Σ y, {x // p x = y} => f z.2.1) :=
    e.summable_iff.mpr hs
  calc
    (∑' x, f x) = ∑' z : Σ y, {x // p x = y}, f z.2.1 := by
      exact e.tsum_eq f |>.symm
    _ = ∑' y, ∑' x : {x // p x = y}, f x.1 :=
      h.tsum_sigma' (fun y => h.sigma_factor y)

/-- The gas partition series grouped by disjoint families of face patterns. -/
theorem interfaceMarkedGas_partition_patterns {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ)
    (hs : Summable (fun c : (interfaceMarkedGasData U hn M β t).Config =>
      ‖(interfaceMarkedGasData U hn M β t).weight c‖)) :
    (∑' c : (interfaceMarkedGasData U hn M β t).Config,
      (interfaceMarkedGasData U hn M β t).weight c) =
    ∑' S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)),
      if ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q then
        ∏ P ∈ S, interfaceMarkedPatternCoefficient U hn M β t P else 0 := by
  let G := interfaceMarkedGasData U hn M β t
  let A := {F : Finset G.Config // ValidFamily G.ov F}
  let p : A → Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)) := fun F => F.1.image G.pattern
  let f : A → ℝ := fun F => ∏ g ∈ F.1, G.weight g
  have hf : Summable f := by
    have hh := (markedGasFamilyEquiv G.ov G.ov_symm).summable_iff.mpr hs.of_norm
    apply hh.congr
    intro F
    exact familyConfig_prod G.ov G.weight (fun g g' h => G.weight_add h) G.weight_zero F.1 F.2
  rw [G.weight_tsum_eq, interfaceGas_tsum_fibers f p hf]
  apply tsum_congr
  intro S
  let e : {F : A // p F = S} ≃
      {F : Finset G.Config // ValidFamily G.ov F ∧ F.image G.pattern = S} :=
    { toFun := fun F => ⟨F.1.1, F.1.2, F.2⟩
      invFun := fun F => ⟨⟨F.1, F.2.1⟩, F.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.symm.tsum_eq]
  by_cases hd : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q
  · rw [if_pos hd]
    exact interfaceMarkedGas_selection_factor U hn M β t S hd hs
  · rw [if_neg hd]
    have hempty : IsEmpty {F : Finset G.Config // ValidFamily G.ov F ∧ F.image G.pattern = S} :=
      ⟨fun F => hd (by
        intro P hP Q hQ hne
        apply interfaceMarkedGas_family_patterns_disjoint U hn M β t F.1 F.2.1
        · rw [F.2.2]; exact hP
        · rw [F.2.2]; exact hQ
        · exact hne)⟩
    letI := hempty
    simp

/-- The disjoint face-pattern completion is positive uniformly in the sector at
sufficiently large weight temperature. -/
theorem interfaceMarkedGas_patternCompletion_pos {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      0 < ∑' S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)),
        if ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q then
          ∏ P ∈ S, interfaceMarkedPatternCoefficient U hn M β t P else 0 := by
  obtain ⟨t₁, hpos⟩ := interfaceMarkedGas_partition_pos U
  obtain ⟨t₂, hsum⟩ := interfaceMarkedGas_summable_uniform U
  refine ⟨max t₁ t₂, fun t ht β n Θ₁ Θ₂ hn M => ?_⟩
  rw [← interfaceMarkedGas_partition_patterns U hn M β t
    (hsum t ((le_max_right _ _).trans ht) β hn M).norm]
  exact hpos t ((le_max_left _ _).trans ht) β hn M

end
end TiltedIsing.Impl.Interface
