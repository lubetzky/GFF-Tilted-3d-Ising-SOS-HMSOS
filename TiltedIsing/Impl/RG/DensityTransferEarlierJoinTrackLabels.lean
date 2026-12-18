-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrack

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private noncomputable def eraseMeasure {m : ℕ} (a : NativeEarlierJoinWord m) : NativeEarlierJoinWord m :=
  { a with measure := 0 }

private theorem childLabels
    {I : Type} (a : NativeEarlierJoinWord 2) (ordinary : I → NativeEarlierJoinWord 0) :
    earlierJoinChildren ordinary a =
      earlierJoinChildren (eraseMeasure ∘ ordinary) (eraseMeasure a) := rfl

private theorem eraseChild
    {I : Type} (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (D' : AdaptedInfraredCutoffData) (g' : ℂ) (L' : ℝ)
    [Fact (0 < packet7InitialRadius D' / 2 * L')]
    (j : ℕ) (a : NativeEarlierJoinWord 2) (ordinary : I → NativeEarlierJoinWord 0)
    (p : earlierJoinChildren ordinary a) :
    eraseMeasure (earlierJoinChild D g L j ordinary a p) =
      eraseMeasure (earlierJoinChild D' g' L' j (eraseMeasure ∘ ordinary) (eraseMeasure a)
        (cast (childLabels a ordinary) p)) := by
  have hCast : cast (childLabels a ordinary) p = p := rfl
  rw [hCast]
  rcases p with ((u | K) | ⟨n, p, K⟩) <;>
    simp only [earlierJoinChild, earlierJoinConnectedWord, eraseMeasure] <;> rfl

private theorem childLabels_congr
    {I : Type} {a a' : NativeEarlierJoinWord 2} {ordinary ordinary' : I → NativeEarlierJoinWord 0}
    (ha : eraseMeasure a = eraseMeasure a') (hOrd : eraseMeasure ∘ ordinary = eraseMeasure ∘ ordinary') :
    earlierJoinChildren ordinary a = earlierJoinChildren ordinary' a' := by
  rw [childLabels a ordinary, childLabels a' ordinary', ha, hOrd]

private theorem eraseChild_heq
    {I : Type} (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (j : ℕ) {a a' : NativeEarlierJoinWord 2} {o o' : I → NativeEarlierJoinWord 0}
    (ha : a = a') (ho : o = o')
    {p : earlierJoinChildren o a} {p' : earlierJoinChildren o' a'} (hp : HEq p p') :
    eraseMeasure (earlierJoinChild D g L j o a p) =
      eraseMeasure (earlierJoinChild D g L j o' a' p') := by
  subst a' o'
  cases hp
  rfl

private theorem eraseChild_congr
    {I : Type} (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (D' : AdaptedInfraredCutoffData) (g' : ℂ) (L' : ℝ)
    [Fact (0 < packet7InitialRadius D' / 2 * L')]
    (j : ℕ) {a a' : NativeEarlierJoinWord 2} {ordinary ordinary' : I → NativeEarlierJoinWord 0}
    (ha : eraseMeasure a = eraseMeasure a') (hOrd : eraseMeasure ∘ ordinary = eraseMeasure ∘ ordinary')
    (p : earlierJoinChildren ordinary a) :
    eraseMeasure (earlierJoinChild D g L j ordinary a p) =
      eraseMeasure (earlierJoinChild D' g' L' j ordinary' a'
        (cast (childLabels_congr ha hOrd) p)) := by
  rw [eraseChild D g L D' g' L' j a ordinary,
    eraseChild D' g' L' D' g' L' j a' ordinary']
  exact eraseChild_heq D' g' L' j ha hOrd
    ((cast_heq _ p).trans ((cast_heq _ _).trans (cast_heq _ p)).symm)

private theorem trackLabels
    {H : Type} (birth birth' : H → NativeEarlierJoinWord 2)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (D' : AdaptedInfraredCutoffData) (g' : ℂ) (L' : ℝ)
    [Fact (0 < packet7InitialRadius D' / 2 * L')]
    (start lag : ℕ) {I : ℕ → Type} (ordinary ordinary' : ∀ j, I j → NativeEarlierJoinWord 0)
    (hBirth : ∀ a, eraseMeasure (birth a) = eraseMeasure (birth' a))
    (hOrd : ∀ j, eraseMeasure ∘ ordinary j = eraseMeasure ∘ ordinary' j) :
    let T := nativeEarlierJoinTrack birth D g L start ordinary lag
    let T' := nativeEarlierJoinTrack birth' D' g' L' start ordinary' lag
    ∃ e : T.1 ≃ T'.1, ∀ a, eraseMeasure (T.2 a) = eraseMeasure (T'.2 (e a)) := by
  induction lag with
  | zero => exact ⟨Equiv.refl H, hBirth⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨Equiv.sigmaCongr e (fun a => Equiv.cast (childLabels_congr (he a) (hOrd (start+n)))), ?_⟩
    rintro ⟨a, p⟩
    exact eraseChild_congr D g L D' g' L' (start+n) (he a) (hOrd (start+n)) p

/-- The degree, colors and directions that specify the occurrences of a labelled
word at any period. -/
@[expose] def earlierJoinWordLabels {m : ℕ} (a : NativeEarlierJoinWord m) :
    Σ f : ℕ, (Fin f → Bool × Bool) × (Fin f → List (Fin 2)) :=
  ⟨a.degree, a.colors, a.dirs⟩

private theorem erase_of_labels {m : ℕ} {a b : NativeEarlierJoinWord m}
    (h : earlierJoinWordLabels a = earlierJoinWordLabels b) :
    eraseMeasure a = eraseMeasure b := by
  cases a with
  | mk fa ca da ha pa ba ma =>
    cases b with
    | mk fb cb db hb pb bb mb =>
      change (⟨fa, ca, da⟩ : Σ f : ℕ, (Fin f → Bool × Bool) × (Fin f → List (Fin 2))) =
        ⟨fb, cb, db⟩ at h
      obtain ⟨hDegree, hLabels⟩ := Sigma.mk.inj_iff.mp h
      subst fb
      have hPair : (ca, da) = (cb, db) := eq_of_heq hLabels
      obtain ⟨hColors, hDirs⟩ := Prod.mk.inj hPair
      subst cb db
      rfl

/-- Coefficient measures and shell covariances may vary with the period while
the list of branches in a propagated joint history has a common index type.
The correspondence preserves the degree, colors and directions of each word. -/
theorem nativeEarlierJoinTrack_equiv_of_labels
    {H : Type} (birth birth' : H → NativeEarlierJoinWord 2)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (D' : AdaptedInfraredCutoffData) (g' : ℂ) (L' : ℝ)
    [Fact (0 < packet7InitialRadius D' / 2 * L')]
    (start lag : ℕ) {I : ℕ → Type} (ordinary ordinary' : ∀ j, I j → NativeEarlierJoinWord 0)
    (hBirth : ∀ a, earlierJoinWordLabels (birth a) = earlierJoinWordLabels (birth' a))
    (hOrd : ∀ j a, earlierJoinWordLabels (ordinary j a) = earlierJoinWordLabels (ordinary' j a)) :
    let T := nativeEarlierJoinTrack birth D g L start ordinary lag
    let T' := nativeEarlierJoinTrack birth' D' g' L' start ordinary' lag
    ∃ e : T.1 ≃ T'.1, ∀ a, earlierJoinWordLabels (T.2 a) = earlierJoinWordLabels (T'.2 (e a)) := by
  obtain ⟨e, he⟩ := trackLabels birth birth' D g L D' g' L' start lag ordinary ordinary'
    (fun a => erase_of_labels (hBirth a)) (fun j => funext fun a => erase_of_labels (hOrd j a))
  refine ⟨e, fun a => ?_⟩
  have hLabels := congrArg (fun word : NativeEarlierJoinWord 2 => earlierJoinWordLabels word) (he a)
  exact hLabels

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
