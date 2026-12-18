-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPatternEquiv

/-! # Selections and separated gas families -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
  (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)

/-- A separated family over a disjoint pattern collection is uniquely specified by one
    group above each pattern. -/
def interfaceMarkedGas_selectionEquiv
    (S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (hd : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q) :
    (∀ P : {P // P ∈ S}, (interfaceMarkedGasData U hn M β t).GroupsAt P.1) ≃
      {F : Finset (interfaceMarkedGasData U hn M β t).Config //
        ValidFamily (interfaceMarkedGasData U hn M β t).ov F ∧
          F.image (interfaceMarkedGasData U hn M β t).pattern = S} :=
  Equiv.ofBijective
    (fun f => ⟨S.attach.image (fun P => (f P).1),
      interfaceMarkedGas_selection_family U hn M β t S hd f⟩)
    ⟨by
      intro f g h
      exact interfaceMarkedGas_selection_injective U hn M β t S f g (congrArg Subtype.val h),
    by
      intro F
      obtain ⟨f, hf⟩ := interfaceMarkedGas_selection_surjective U hn M β t S F.1 F.2.1 F.2.2
      exact ⟨f, Subtype.ext hf⟩⟩

/-- The product of group activities is preserved by the selection equivalence. -/
theorem interfaceMarkedGas_selection_prod
    (S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (f : ∀ P : {P // P ∈ S}, (interfaceMarkedGasData U hn M β t).GroupsAt P.1) :
    (∏ g ∈ S.attach.image (fun P => (f P).1), interfaceMarkedGroupActivity' U hn M β t g) =
      ∏ P ∈ S.attach, interfaceMarkedGroupActivity' U hn M β t (f P).1 := by
  apply Finset.prod_image
  intro P hP Q hQ he
  apply Subtype.ext
  have hp := congrArg (interfaceMarkedGasData U hn M β t).pattern he
  simpa only [(f P).2.2, (f Q).2.2] using hp

/-- Reindex the total activity of families with fixed patterns by selections. -/
theorem interfaceMarkedGas_selection_tsum
    (S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (hd : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q) :
    (∑' F : {F : Finset (interfaceMarkedGasData U hn M β t).Config //
        ValidFamily (interfaceMarkedGasData U hn M β t).ov F ∧
          F.image (interfaceMarkedGasData U hn M β t).pattern = S},
      ∏ g ∈ F.1, interfaceMarkedGroupActivity' U hn M β t g) =
    ∑' f : (∀ P : {P // P ∈ S}, (interfaceMarkedGasData U hn M β t).GroupsAt P.1),
      ∏ P ∈ S.attach, interfaceMarkedGroupActivity' U hn M β t (f P).1 := by
  rw [← (interfaceMarkedGas_selectionEquiv U hn M β t S hd).tsum_eq]
  apply tsum_congr
  intro f
  exact interfaceMarkedGas_selection_prod U hn M β t S f

/-- Absolute summability of gas weights passes to selections over any fixed pattern family. -/
theorem interfaceMarkedGas_selection_summable
    (S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (hd : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q)
    (hs : Summable (fun c : (interfaceMarkedGasData U hn M β t).Config =>
      ‖(interfaceMarkedGasData U hn M β t).weight c‖)) :
    Summable (fun f : (∀ P : {P // P ∈ S},
        (interfaceMarkedGasData U hn M β t).GroupsAt P.1) =>
      ‖∏ P ∈ S.attach, interfaceMarkedGroupActivity' U hn M β t (f P).1‖) := by
  let G := interfaceMarkedGasData U hn M β t
  let e := interfaceMarkedGas_selectionEquiv U hn M β t S hd
  let j : _ → {F : Finset G.Config // ValidFamily G.ov F} :=
    fun f => ⟨(e f).1, (e f).2.1⟩
  have hj : Function.Injective j := by
    intro f g h
    apply e.injective
    apply Subtype.ext
    simpa only [j] using congrArg Subtype.val h
  have hh := hs.comp_injective ((markedGasFamilyEquiv G.ov G.ov_symm).injective.comp hj)
  apply hh.congr
  intro f
  have hw := familyConfig_prod G.ov G.weight (fun g g' h => G.weight_add h)
    G.weight_zero (j f).1 (j f).2
  change ‖G.weight (familyConfig (j f).1)‖ = _
  rw [hw]
  congr 1
  exact interfaceMarkedGas_selection_prod U hn M β t S f

end
end TiltedIsing.Impl.Interface
