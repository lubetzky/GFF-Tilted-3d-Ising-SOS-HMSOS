-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedLift
import Mathlib.Tactic

/-! # Splitting a labelled period fibre at a prescribed physical root -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- Jointly translate all input lifts after fixing the unique occurrence of
the prescribed root cell. Every assignment of input periods has exactly
one such decomposition (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeUV_fibre_rootedPeriodEquiv
    {Γ : AddSubgroup HexCoord} {n : ℕ} (root : Fin n) (cells : Finset HexCoord)
    (x : HexCoord)
    (hi : Set.InjOn (QuotientAddGroup.mk' Γ) (cells : Set HexCoord))
    (hx : QuotientAddGroup.mk' Γ x ∈ cells.image (QuotientAddGroup.mk' Γ)) :
    let Rooted := {Z : Fin n → Γ //
      x ∈ @Finset.image HexCoord HexCoord (fun u v => Classical.propDecidable (u = v))
        (fun v => v + (Z root).val) cells}
    ∃ e : (Rooted × Γ) ≃ (Fin n → Γ), ∀ Z v, e Z v = Z.1.val v + Z.2 := by
  intro Rooted
  obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
  let pin : Γ := ⟨x - y, QuotientAddGroup.eq_iff_sub_mem.mp hxy.symm⟩
  have hroot (z : Γ) :
      x ∈ @Finset.image HexCoord HexCoord (fun u v => Classical.propDecidable (u = v))
        (fun v => v + z.val) cells ↔ z = pin := by
    constructor
    · intro hm
      obtain ⟨y', hy'mem, h⟩ := (@Finset.mem_image HexCoord HexCoord
        (fun u v => Classical.propDecidable (u = v)) _ _ _).mp hm
      have hzero : QuotientAddGroup.mk' Γ z.val = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr z.property
      have hy' : QuotientAddGroup.mk' Γ y' = QuotientAddGroup.mk' Γ x := by
        rw [← h, map_add, hzero, add_zero]
      have he := hi hy'mem hy (hy'.trans hxy.symm)
      apply Subtype.ext
      change z.val = x - y
      rw [← h, he]
      abel
    · rintro rfl
      exact (@Finset.mem_image HexCoord HexCoord
        (fun u v => Classical.propDecidable (u = v)) _ _ _).mpr
          ⟨y, hy, by change y + (x - y) = x; abel⟩
  let remove (Z : Fin n → Γ) (v : Fin n) := Z v - (Z root - pin)
  have hp (Z : Fin n → Γ) : remove Z root = pin := by simp [remove]
  let E : (Rooted × Γ) ≃ (Fin n → Γ) :=
    { toFun := fun Z v => Z.1.val v + Z.2
      invFun := fun Z => (⟨remove Z, (hroot _).mpr (hp Z)⟩, Z root - pin)
      left_inv := by
        intro Z
        have hz : Z.1.val root = pin := (hroot _).mp Z.1.property
        apply Prod.ext
        · apply Subtype.ext
          funext v
          change Z.1.val v + Z.2 - (Z.1.val root + Z.2 - pin) = Z.1.val v
          rw [hz]
          abel
        · change Z.1.val root + Z.2 - pin = Z.2
          rw [hz]
          abel
      right_inv := by
        intro Z
        funext v
        exact sub_add_cancel _ _ }
  exact ⟨E, fun _ _ => rfl⟩

/-- Reindex the actual signed sum by its rooted relative lifts and their
common translations. Absolute summability permits grouping the common
translations first (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeUV_fibre_tsum_eq_rootedPeriods
    {Γ : AddSubgroup HexCoord} {n : ℕ} (root : Fin n) (cells : Finset HexCoord)
    (x : HexCoord)
    (hi : Set.InjOn (QuotientAddGroup.mk' Γ) (cells : Set HexCoord))
    (hx : QuotientAddGroup.mk' Γ x ∈ cells.image (QuotientAddGroup.mk' Γ))
    (k : (Fin n → Γ) → ℂ) (hk : Summable (fun d => ‖k d‖)) :
    let Rooted := {Z : Fin n → Γ //
      x ∈ @Finset.image HexCoord HexCoord (fun u v => Classical.propDecidable (u = v))
        (fun v => v + (Z root).val) cells}
    (∑' d, k d) = ∑' Z : Rooted, ∑' t : Γ, k (fun v => Z.val v + t) := by
  intro Rooted
  obtain ⟨e, he⟩ := lastModeUV_fibre_rootedPeriodEquiv root cells x hi hx
  have hnorm : Summable (fun p : Rooted × Γ => ‖k (e p)‖) := e.summable_iff.mpr hk
  have hs := hnorm.of_norm
  have hrow (Z : Rooted) : Summable (fun t : Γ => k (e (Z, t))) :=
    hs.comp_injective fun a b h => congrArg Prod.snd h
  rw [← e.tsum_eq k]
  refine (hs.tsum_prod' hrow).trans ?_
  apply tsum_congr
  intro Z
  apply tsum_congr
  intro t
  exact congrArg k (funext (he (Z, t)))

end TiltedIsing.Impl.Transfer
