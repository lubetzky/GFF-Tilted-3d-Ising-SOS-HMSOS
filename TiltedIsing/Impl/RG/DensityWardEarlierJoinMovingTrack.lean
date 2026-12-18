-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardEarlierJoinPlaneChild

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The moving torus coefficients on the labels of the signed plane history. -/
@[expose] noncomputable def nativeEarlierJoinMovingTrack
    {H : Type} (birth : H → NativeEarlierJoinWord 2)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)] (start : ℕ)
    {I : ℕ → Type} (ordinary : ∀ j, I j → NativeEarlierJoinWord 0)
    (A : ∀ a, VM (birth a).degree 2) (O : ∀ j k, VM (ordinary j k).degree 0) :
    ∀ lag, (a : (nativeEarlierJoinPlaneTrack birth D g start ordinary lag).1) →
      VM ((nativeEarlierJoinPlaneTrack birth D g start ordinary lag).2 a).degree 2
  | 0, a => A a
  | n+1, ⟨a,p⟩ =>
    let prev := (nativeEarlierJoinPlaneTrack birth D g start ordinary n).2 a
    let U := nativeEarlierJoinMovingTrack birth D g L start ordinary A O n a
    let child := earlierJoinChild D g L (start+n)
      (fun k => {ordinary (start+n) k with measure := O (start+n) k})
      {prev with measure := U} p
    cast (congrArg (fun f => VM f 2) (earlierJoinChild_degree_eq_plane D g L (start+n)
      (ordinary (start+n)) prev p U (O (start+n)))) child.measure

private theorem earlierJoinChild_eq_plane_with_measure
    {I : Type} (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ)
    (ordinary : I → NativeEarlierJoinWord 0) (a : NativeEarlierJoinWord 2)
    (p : earlierJoinChildren ordinary a) (A : VM a.degree 2)
    (O : ∀ k, VM (ordinary k).degree 0) :
    let torus := earlierJoinChild D g L j (fun k => {ordinary k with measure := O k})
      {a with measure := A} p
    let plane := earlierJoinPlaneChild D g j ordinary a p
    torus = {plane with measure := cast (congrArg (fun f => VM f 2)
      (earlierJoinChild_degree_eq_plane D g L j ordinary a p A O)) torus.measure} := by
  rcases p with ((u | K) | ⟨n, pick, K⟩) <;>
    simp only [earlierJoinChild, earlierJoinPlaneChild, earlierJoinConnectedWord] <;> rfl

private theorem earlierJoinChild_congr_root
    {I : Type} (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ)
    (ordinary : I → NativeEarlierJoinWord 0) {u v : NativeEarlierJoinWord 2} (h : u = v)
    {a : earlierJoinChildren ordinary u} {b : earlierJoinChildren ordinary v} (hab : HEq a b) :
    earlierJoinChild D g L j ordinary u a = earlierJoinChild D g L j ordinary v b := by
  subst v
  cases hab
  rfl

/-- The moving coefficients give the original signed torus words after
reindexing by the occurrence labels of the plane history. -/
theorem nativeEarlierJoinMovingTrack_eq_torus
    {H : Type} (birth : H → NativeEarlierJoinWord 2)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)] (start : ℕ)
    {I : ℕ → Type} (ordinary : ∀ j, I j → NativeEarlierJoinWord 0)
    (A : ∀ a, VM (birth a).degree 2) (O : ∀ j k, VM (ordinary j k).degree 0) (lag : ℕ) :
    let U := nativeEarlierJoinTrack (fun a => {birth a with measure := A a}) D g L start
      (fun j k => {ordinary j k with measure := O j k}) lag
    let V := nativeEarlierJoinPlaneTrack birth D g start ordinary lag
    let M := nativeEarlierJoinMovingTrack birth D g L start ordinary A O lag
    ∃ e : U.1 ≃ V.1, ∀ a, U.2 a = {(V.2 (e a)) with measure := M (e a)} := by
  induction lag with
  | zero => exact ⟨Equiv.refl H, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    let U := nativeEarlierJoinTrack (fun a => {birth a with measure := A a}) D g L start
      (fun j k => {ordinary j k with measure := O j k}) n
    let V := nativeEarlierJoinPlaneTrack birth D g start ordinary n
    let M := nativeEarlierJoinMovingTrack birth D g L start ordinary A O n
    let o := fun k => {ordinary (start+n) k with measure := O (start+n) k}
    have h (a : U.1) : earlierJoinChildren o (U.2 a) =
        earlierJoinChildren (ordinary (start+n)) (V.2 (e a)) := by
      rw [show U.2 a = {(V.2 (e a)) with measure := M (e a)} from he a]
      rfl
    simp only [nativeEarlierJoinTrack, nativeEarlierJoinPlaneTrack]
    refine ⟨Equiv.sigmaCongr e (fun a => Equiv.cast (h a)), ?_⟩
    rintro ⟨a,p⟩
    let child := earlierJoinPlaneChild D g (start+n) (ordinary (start+n)) (V.2 (e a)) (cast (h a) p)
    let coeff := nativeEarlierJoinMovingTrack birth D g L start ordinary A O (n+1) ⟨e a,cast (h a) p⟩
    change earlierJoinChild D g L (start+n) o (U.2 a) p = {child with measure := coeff}
    have hp : HEq p (cast (h a) p) := (cast_heq _ _).symm
    have hRoot : U.2 a = {(V.2 (e a)) with measure := M (e a)} := he a
    have hChild := earlierJoinChild_eq_plane_with_measure D g L (start+n)
      (ordinary (start+n)) (V.2 (e a)) (cast (h a) p) (M (e a)) (O (start+n))
    exact (earlierJoinChild_congr_root D g L (start+n) o hRoot hp).trans hChild

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
