-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceTranslations
public import TiltedIsing.Impl.Transfer.VolumeTranslation
public import TiltedIsing.Impl.Transfer.PhysicalSosLawNode
public import TiltedIsing.Impl.Interface.Perturbation
import TiltedIsing.Impl.Tetris.SortingPeriodic

/-! # Third-stage interface volume under vertical translation

This is the interface clause of the common-volume argument in
`prop:physical-interface-law#orbit-correspondence`, the proof of Proposition 6.19 [`prop:physical-interface-law`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris

/-- The height of the actual third-stage SOS image of an unbounded interface
(the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
noncomputable def physicalInterfaceThirdStageHeight {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : ℤ × ℤ → ℤ :=
  TiltedIsing.columnHeight (tetris 2 I.1)

/-- The common volume of an interface is the source height volume of its third-stage image
(the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
noncomputable def physicalInterfaceThirdStageVolume (n : ℕ+) {Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : ℤ :=
  physicalHmsosVolume n (physicalInterfaceThirdStageHeight I)

theorem physicalInterface_columnHeight_cubeTranslate (σ : Cube → Bool)
    (hσ : HasFiberEnds 2 σ) (v : Cube) :
    TiltedIsing.columnHeight (fun c => σ (c-v)) =
      physicalHmsosTranslate v (TiltedIsing.columnHeight σ) := by
  funext x
  rw [← charge_column_eq_columnHeight _ x]
  change charge (fun z => σ (x.1-v.1,x.2-v.2.1,z-v.2.2)) =
    TiltedIsing.columnHeight σ (x.1-v.1,x.2-v.2.1) + v.2.2
  have he := charge_shift (fiber 2 σ (x.1-v.1,x.2-v.2.1,0))
    (hσ _) v.2.2
  rw [charge_column_eq_columnHeight σ (x.1-v.1,x.2-v.2.1)] at he
  exact he

private theorem height_eq_of_shifted_cut_interface {a b d : ℤ}
    (h : ∀ z : ℤ, decide (z - d < a) = decide (z < b)) : a = b - d := by
  have h0 := h b
  have h1 := h (b - 1)
  have hleft : a ≤ b - d := by
    by_contra hn
    have hlt : b - d < a := lt_of_not_ge hn
    have ht : decide (b - d < a) = true := decide_eq_true hlt
    rw [h0] at ht
    simp at ht
  have hright : b - d ≤ a := by
    have ht : decide (b - 1 - d < a) = true := by
      have hR : decide (b - 1 < b) = true := decide_eq_true (by omega)
      rw [hR] at h1
      exact h1
    have hlt : b - 1 - d < a := of_decide_eq_true ht
    omega
  omega

private theorem columnHeight_tetris_periodic {n Θ₁ Θ₂ : ℕ+}
    (K : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ K) :
    TiltedIsing.columnHeight (tetris 2 σ) ∈ fGamma n Θ₁ Θ₂ := by
  have hτ : tetris 2 σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ K :=
    tetris_mem_tiltedConfigs n Θ₁ Θ₂ K σ hσ 2
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K (tetris 2 σ) hτ 2
  have hgraph : IsGraphConfiguration (tetris 2 σ) :=
    tetris_vertical_graph σ (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K σ hσ 2)
  intro x
  constructor
  · apply height_eq_of_shifted_cut_interface
    intro z
    have hp := (hτ.1 (x.1, x.2, z)).1
    change (tetris 2 σ) (x.1 + (n : ℕ), x.2, z - (Θ₁ : ℕ)) =
      (tetris 2 σ) (x.1, x.2, z) at hp
    calc
      decide (z - (Θ₁ : ℕ) < TiltedIsing.columnHeight (tetris 2 σ)
          (x.1 + (n : ℕ), x.2)) =
          (tetris 2 σ) (x.1 + (n : ℕ), x.2, z - (Θ₁ : ℕ)) :=
            (hgraph (x.1 + (n : ℕ), x.2) (z - (Θ₁ : ℕ))).symm
      _ = (tetris 2 σ) (x.1, x.2, z) := hp
      _ = decide (z < TiltedIsing.columnHeight (tetris 2 σ) x) :=
            hgraph x z
  · apply height_eq_of_shifted_cut_interface
    intro z
    have hp := (hτ.1 (x.1, x.2, z)).2
    change (tetris 2 σ) (x.1, x.2 + (n : ℕ), z - (Θ₂ : ℕ)) =
      (tetris 2 σ) (x.1, x.2, z) at hp
    calc
      decide (z - (Θ₂ : ℕ) < TiltedIsing.columnHeight (tetris 2 σ)
          (x.1, x.2 + (n : ℕ))) =
          (tetris 2 σ) (x.1, x.2 + (n : ℕ), z - (Θ₂ : ℕ)) :=
            (hgraph (x.1, x.2 + (n : ℕ)) (z - (Θ₂ : ℕ))).symm
      _ = (tetris 2 σ) (x.1, x.2, z) := hp
      _ = decide (z < TiltedIsing.columnHeight (tetris 2 σ) x) :=
            hgraph x z

/-- The actual third-stage height belongs to the periodic HMSOS class
(the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
theorem physicalInterfaceThirdStageHeight_periodic {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    physicalInterfaceThirdStageHeight I ∈ fGamma n Θ₁ Θ₂ := by
  obtain ⟨K, hK, _⟩ := I.2
  exact columnHeight_tetris_periodic K I.1 hK

/-- The third-stage height transforms by the common vertical translation
(the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
theorem physicalInterfaceThirdStageHeight_vertical {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (k : ℤ) :
    physicalInterfaceThirdStageHeight (physicalInterfaceVerticalAction k I) =
      physicalHmsosTranslate (0, 0, k) (physicalInterfaceThirdStageHeight I) := by
  obtain ⟨K, hK, _⟩ := I.2
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K I.1 hK 2
  have htranslate :
      tetris 2 (physicalInterfaceVerticalAction k I).1 =
        (fun c => tetris 2 I.1 (c - (0, 0, k))) := by
    rw [physicalInterfaceVerticalAction_val]
    funext c
    change tetris 2 (fun x => I.1 (x + (0, 0, -k))) c = _
    have ht := tetris_translate 2 I.1 hends (0, 0, -k) c
    have hv : c + (0, 0, -k) = c - (0, 0, k) := by
      ext <;> simp [Prod.add_def, Prod.sub_def] <;> ring
    rw [hv] at ht
    exact ht
  have hsorted : tetris 2 I.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ K :=
    tetris_mem_tiltedConfigs n Θ₁ Θ₂ K I.1 hK 2
  rw [physicalInterfaceThirdStageHeight, physicalInterfaceThirdStageHeight, htranslate]
  exact physicalInterface_columnHeight_cubeTranslate (tetris 2 I.1)
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K (tetris 2 I.1) hsorted 2) (0, 0, k)

/-! **Statement — interface volume translation clause**

Verbatim Lean statement:

```lean
theorem physicalInterfaceThirdStageVolume_vertical (n : ℕ+)
    {Θ₁ Θ₂ : ℕ+} (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (k : ℤ) :
    physicalInterfaceThirdStageVolume n (physicalInterfaceVerticalAction k I) -
      physicalInterfaceThirdStageVolume n I = (n : ℤ)^2 * k
```

* The interface `I` and vertical shift `k` are universally quantified.
* `physicalInterfaceThirdStageVolume` is `V(T₃ I)` by definition, as required in the proof of Proposition 6.19 [`prop:physical-interface-law`].
* The volume increment is the vertical specialization of the proof of Proposition 6.10 [`prop:history-rooting`].
-/
theorem physicalInterfaceThirdStageVolume_vertical (n : ℕ+)
    {Θ₁ Θ₂ : ℕ+} (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (k : ℤ) :
    physicalInterfaceThirdStageVolume n (physicalInterfaceVerticalAction k I) -
      physicalInterfaceThirdStageVolume n I = (n : ℤ)^2 * k := by
  rw [physicalInterfaceThirdStageVolume, physicalInterfaceThirdStageVolume,
    physicalInterfaceThirdStageHeight_vertical]
  have hperiod := columnHeight_tetris_periodic (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
    I.2.choose I.1 I.2.choose_spec.1
  simpa using volume_translation_charge n Θ₁ Θ₂
    (physicalInterfaceThirdStageHeight I) hperiod (0, 0, k)

/-! **Statement — common volume along the sorting history**

Verbatim Lean statement:

```lean
theorem physicalInterfaceThirdStageVolume_lowerSortings {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    physicalInterfaceThirdStageVolume n I =
        rootingVolume n (physicalInterfaceThirdStageHeight I) ∧
      rootingVolume n (physicalInterfaceThirdStageHeight I) =
        rootingVolume n (physicalSosT2Height (physicalInterfaceThirdStageHeight I)) ∧
      rootingVolume n (physicalSosT2Height (physicalInterfaceThirdStageHeight I)) =
        rootingVolume n
          (physicalSosFinalHeight (physicalInterfaceThirdStageHeight I))
```

* `I` is universally quantified over the actual bubble-free interface carrier.
* The first equality identifies the source volume `V(I)=V(T₃ I)` with the rooted height sum.
* The next equality is the second-to-first SOS sorting volume preservation.
* The final equality is the first sorting volume preservation to the monotone reference.
* Source: the proof of Proposition 6.19 [`prop:physical-interface-law`]; the latter two clauses are delivered by
  `physicalSos_rootingTransfer`.
-/
theorem physicalInterfaceThirdStageVolume_lowerSortings {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    physicalInterfaceThirdStageVolume n I =
        rootingVolume n (physicalInterfaceThirdStageHeight I) ∧
      rootingVolume n (physicalInterfaceThirdStageHeight I) =
        rootingVolume n (physicalSosT2Height (physicalInterfaceThirdStageHeight I)) ∧
      rootingVolume n (physicalSosT2Height (physicalInterfaceThirdStageHeight I)) =
        rootingVolume n
          (physicalSosFinalHeight (physicalInterfaceThirdStageHeight I)) := by
  have harea : physicalInterfaceThirdStageVolume n I =
      rootingVolume n (physicalInterfaceThirdStageHeight I) := by
    simp [physicalInterfaceThirdStageVolume, physicalInterfaceThirdStageHeight,
      physicalHmsosVolume, rootingVolume, ← Fin.sum_univ_eq_sum_range]
  have hperiod := columnHeight_tetris_periodic (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
    I.2.choose I.1 I.2.choose_spec.1
  let S : PhysicalSosHeightClass n Θ₁ Θ₂ :=
    ⟨physicalInterfaceThirdStageHeight I, hperiod⟩
  have htransfer := physicalSos_rootingTransfer 1 (by norm_num) n Θ₁ Θ₂
  rcases htransfer with ⟨_, _, hvol⟩
  exact ⟨harea, hvol S⟩

end TiltedIsing.Impl.Transfer

end
