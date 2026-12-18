-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RequestTransportComp

/-! # Composition on complete Wick labels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem allocation_cast_heq {α : Type} {n l k : ℕ}
    (e : l = n) (f : k = n) (a : Fin n → α) :
    HEq (fun i => a (Fin.cast e i)) (fun i => a (Fin.cast f i)) := by
  cases e
  cases f
  rfl

private theorem allocation_sigma_heq {α γ : Type}
    {n k : ℕ} (e : n = k) {a : Fin n → α} {b : Fin k → α}
    (h : HEq a b) {c d : γ} (hc : c = d) :
    HEq (⟨a, c⟩ : (_ : Fin n → α) × γ) (⟨b, d⟩ : (_ : Fin k → α) × γ) := by
  cases e
  cases eq_of_heq h
  cases hc
  rfl

/-- Ordered centers retain their labels under consecutive shifts. -/
theorem item5TranslateCenters_add {N : ℕ} (s t : Pt) (z : Fin N → JetLeg × Pt) :
    item5TranslateCenters N t (item5TranslateCenters N s z) = item5TranslateCenters N (s + t) z :=
  funext fun i => Prod.ext rfl (add_assoc (z i).2 s t)

/-- The marked label keeps the allocation, channel, child components and
selected occurrence under two consecutive shifts. -/
theorem Item5CenteredAddress.translateWord_add {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (v : Item5CenteredAddress a e) (s t : Pt) :
    HEq (translateWord t (translateWord s v)) (translateWord (s + t) v) := by
  rcases v with ⟨owner, h, z, c, k⟩
  let e₁ := e.map (item5TranslateSource s)
  let e₂ := e₁.map (item5TranslateSource t)
  let e₃ := e.map (item5TranslateSource (s + t))
  let es : e₁.length = e.length := List.length_map ..
  let et : e₂.length = e₁.length := List.length_map ..
  let est : e₃.length = e.length := List.length_map ..
  let tail (w : Fin (q + q) → JetLeg × Pt) :
      (h : ChannelIx a) ×
        ((_ : Fin (q + q) → JetLeg × Pt) ×
          ((_ : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent) × Item5WickMark h)) :=
    ⟨h, w, c, k⟩
  change HEq (⟨fun i => owner (Fin.cast es (Fin.cast et i)),
      tail (item5TranslateCenters (q + q) t (item5TranslateCenters (q + q) s z))⟩ :
      Item5CenteredAddress a e₂)
    (⟨fun i => owner (Fin.cast est i), tail (item5TranslateCenters (q + q) (s + t) z)⟩ :
      Item5CenteredAddress a e₃)
  have howner : (fun i => owner (Fin.cast es (Fin.cast et i))) =
      fun i => owner (Fin.cast (et.trans es) i) :=
    funext fun i => congrArg owner (Fin.cast_cast ..)
  rw [howner]
  exact allocation_sigma_heq ((et.trans es).trans est.symm)
    (allocation_cast_heq (et.trans es) est owner) (congrArg tail (item5TranslateCenters_add s t z))

/-- The untouched label keeps the same ordered child components and
contracted centers under two consecutive shifts. -/
theorem Item5CenteredUnmarkedAddress.translateWord_add {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (v : Item5CenteredUnmarkedAddress a e) (s t : Pt) :
    HEq (translateWord t (translateWord s v)) (translateWord (s + t) v) := by
  rcases v with ⟨owner, h, z, c⟩
  let e₁ := e.map (item5TranslateSource s)
  let e₂ := e₁.map (item5TranslateSource t)
  let e₃ := e.map (item5TranslateSource (s + t))
  let es : e₁.length = e.length := List.length_map ..
  let et : e₂.length = e₁.length := List.length_map ..
  let est : e₃.length = e.length := List.length_map ..
  let tail (w : Fin (q + q) → JetLeg × Pt) :
      (_ : ChannelIx a) × ((Fin (q + q) → JetLeg × Pt) ×
        ((i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent)) :=
    ⟨h, w, c⟩
  change HEq (⟨fun i => owner (Fin.cast es (Fin.cast et i)),
      tail (item5TranslateCenters (q + q) t (item5TranslateCenters (q + q) s z))⟩ :
      Item5CenteredUnmarkedAddress a e₂)
    (⟨fun i => owner (Fin.cast est i), tail (item5TranslateCenters (q + q) (s + t) z)⟩ :
      Item5CenteredUnmarkedAddress a e₃)
  have howner : (fun i => owner (Fin.cast es (Fin.cast et i))) =
      fun i => owner (Fin.cast (et.trans es) i) :=
    funext fun i => congrArg owner (Fin.cast_cast ..)
  rw [howner]
  exact allocation_sigma_heq ((et.trans es).trans est.symm)
    (allocation_cast_heq (et.trans es) est owner) (congrArg tail (item5TranslateCenters_add s t z))

end TiltedIsing.Impl.RG.Packet3
