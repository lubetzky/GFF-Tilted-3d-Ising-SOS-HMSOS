-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RootArithmetic
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSinePencilReserve

/-! # Primitive controls at the actual points of the scaled endpoint ball -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric

/-- The full scaled ball supplies the old-unit shell and displacement
bounds of the ordinary root induction. The shared sine radius is
chosen from the two primitive realizations before varying the pencil. -/
theorem Item4Pencil.rootControls_of_scaledBall {D : KernelChart} {J : ℕ}
    {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (κ c₁ cΓ M r : ℝ)
    (hM : 1 ≤ M) (hr : r ≤ 1) (hε : 0 ≤ P.activity)
    (hcap : (1 + r) * P.activity ≤ 1 / 96)
    (hη : ∀ k ≤ J, 0 < P.relativeActivity k)
    (h₀ : (P.history 0).2 = 0) (hRef : 1 + P.ratio ≠ 0)
    (hh : ∀ k < J, ‖(P.history (k + 1)).1‖ ≤ P.activity ∧
      ‖(P.history (k + 1)).2‖ ≤ P.activity)
    (S₀ : JetKernelTreeShellControl (P.basePair 0) (κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell 0) c₁ cΓ)
    (T₀ : JetKernelTreeShellControl (P.covarianceDirection 0) (κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell 0) (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ))
    (hShell : ∀ k < J, let s := infraredScale D.shell (k + 1)
      let η := P.relativeActivity (k + 1)
      let G := P.basePair (k + 1)
      let dG := P.covarianceDirection (k + 1)
      match D.loc with
      | .taylor =>
        Nonempty (JetKernelTreeShellControl G (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
        Nonempty (JetKernelTreeShellControl dG (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
      | .sine =>
        Nonempty (SineBranchShellControl G κ s c₁ cΓ M) ∧
        Nonempty (SineBranchShellControl dG κ s (η * c₁) (η * cΓ) M)) :
    let E := Item4EndpointCoordinates D.p Q J
    let a (y : E) := y.pencil P.activity P.relativeActivity P.ratio
    let u (y : E) := P.history + (a y).history
    let gOld (k : ℕ) (y : E) := (P.basePair k).perturb (P.covarianceDirection k) ((a y).1.covariance k)
    let g (y : E) := D.item4Pair P.history (u y) P.covarianceDirection (a y).1.covariance
    (∀ y ∈ ball 0 r, Nonempty (JetKernelTreeShellControl (g y 0)
      (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D.shell 0) (2 * c₁) (2 * cΓ))) ∧
    (∀ k < J, ∀ y ∈ ball 0 r, ‖(u y (k + 1)).1‖ ≤ (1 + r) * P.activity ∧
      ‖(u y (k + 1)).2‖ ≤ (1 + r) * P.activity ∧ ‖(u y (k + 1)).2‖ ≤ 1 / 96) ∧
    ∀ k < J, ∃ radius : ℝ, 0 ≤ radius ∧
      (∀ y ∈ ball 0 r, ∃ S : JetKernelTreeShellControl (gOld (k + 1) y)
        (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D.shell (k + 1)) (2 * c₁) (2 * cΓ),
        D.loc = .sine → S.HasDisplacementBound radius) ∧
      (D.loc = .sine → radius ≤ M * infraredScale D.shell (k + 1) ∧
        ∀ y ∈ ball 0 r, ∀ (l m : JetLeg) (a b : Option (Fin 2)),
          let s := infraredScale D.shell (k + 1)
          let G (x : Pt) := ‖sineWickCovariance (gOld (k + 1) y).value a b (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
          Summable G ∧ (∑' x, G x) ≤ (2 * c₁ / s) *
            ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
            ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) := by
  intro E a u gOld g
  have hball (y : E) (hy : y ∈ ball 0 r) :=
    P.scaledBall_of_admissible r hr hε hcap hη h₀ hRef hh y hy
  have hθ (y : E) (hy : y ∈ ball 0 r) (k : ℕ) (hk : k ≤ J) :
      ‖(a y).1.covariance k‖ ≤ (P.relativeActivity k)⁻¹ := ((hball y hy).2.2.1 k hk).1
  refine ⟨fun y hy => ⟨S₀.perturb T₀ (hη 0 (Nat.zero_le J)) _ (hθ y hy 0 (Nat.zero_le J))⟩,
    ?_, ?_⟩
  · intro k hk y hy
    obtain ⟨hL, hZ⟩ := (hball y hy).2.2.2 k hk
    exact ⟨hL, hZ, hZ.trans hcap⟩
  intro k hk
  have hη' := hη (k + 1) (Nat.succ_le_of_lt hk)
  have hθ' (y : E) (hy : y ∈ ball 0 r) := hθ y hy (k + 1) (Nat.succ_le_of_lt hk)
  have h := hShell k hk
  cases hD : D.loc
  · rw [hD] at h
    obtain ⟨⟨S⟩, ⟨T⟩⟩ := h
    refine ⟨0, le_rfl, fun y hy => ⟨S.perturb T hη' _ (hθ' y hy), ?_⟩, ?_⟩
    · intro he
      exact Loc.noConfusion he
    · intro he
      exact Loc.noConfusion he
  · rw [hD] at h
    obtain ⟨⟨S⟩, ⟨T⟩⟩ := h
    obtain ⟨S', T', he, _⟩ := S.exists_sharedRadius T hM
    let R := S'.radius
    let F (y : E) (hy : y ∈ ball 0 r) := S'.perturbWithSharedRadius T' he hη' _ (hθ' y hy)
    refine ⟨R, S'.radius_nonneg, ?_, fun _ => ⟨S'.radius_le, ?_⟩⟩
    · intro y hy
      have h := (F y hy).val.displacement
      rw [(F y hy).property] at h
      exact ⟨(F y hy).val.shell, fun _ => h⟩
    · intro y hy l m a b
      have h := (F y hy).val.lines l m a b
      rw [(F y hy).property] at h
      exact h

end TiltedIsing.Impl.RG.Packet3
