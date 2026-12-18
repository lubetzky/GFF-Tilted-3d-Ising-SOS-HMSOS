-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveCoordinates
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedDatumTransport
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellLineEnvelope
import TiltedIsing.Impl.RG.InfraredTorusDistance

/-! # Planar parent-line masses on quotient displacement fibres -/

public section

namespace TiltedIsing.Impl.RG

open Transfer

local notation "Q[" Γ "]" => ((ℤ × ℤ) ⧸ Γ)

private theorem imageFiber_tsum (Γ : AddSubgroup (ℤ × ℤ)) (q : Q[Γ]) (f : ℤ × ℤ → ℝ) :
    (∑' x : {x : ℤ × ℤ // (x : Q[Γ]) = q}, f x.val) =
      ∑' γ : Γ, f (infraredTorusImageEquiv Γ (q, γ)) := by
  let eq : Γ ≃ {x : ℤ × ℤ // (x : Q[Γ]) = q} :=
    { toFun := fun γ => ⟨infraredTorusImageEquiv Γ (q, γ), infraredTorusImageEquiv_quotient Γ q γ⟩
      invFun := fun x => ((infraredTorusImageEquiv Γ).symm x.val).2
      left_inv := fun γ => congrArg Prod.snd ((infraredTorusImageEquiv Γ).symm_apply_apply (q, γ))
      right_inv := fun x => by
        apply Subtype.ext
        have h := (infraredTorusImageEquiv Γ).apply_symm_apply x.val
        have hq := (infraredTorusImageEquiv_quotient Γ _ _).symm.trans (congrArg
          (fun z : ℤ × ℤ => (z : Q[Γ])) h)
        change ((infraredTorusImageEquiv Γ).symm x.val).1 = (x.val : Q[Γ]) at hq
        change infraredTorusImageEquiv Γ (q, ((infraredTorusImageEquiv Γ).symm x.val).2) = x.val
        have he : ((infraredTorusImageEquiv Γ).symm x.val).1 = q := hq.trans x.property
        have hp : (q, ((infraredTorusImageEquiv Γ).symm x.val).2) =
            (infraredTorusImageEquiv Γ).symm x.val := Prod.ext he.symm rfl
        exact (congrArg (infraredTorusImageEquiv Γ) hp).trans h }
  exact (eq.tsum_eq (fun x => f x.val)).symm

/-- A quotient fibre of the weighted planar line has the mass of its positive
image envelope in the same Gram normalization. -/
theorem finiteVolumeBBFLiftedUnitPairing_fiber_tsum_eq_imageEnvelope
    (Γ : AddSubgroup (ℤ × ℤ)) (D : AdaptedInfraredCutoffData) (k : ℕ)
    (w cg : ℝ) (hcg : 0 < cg)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ i x, ‖τ i x‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (l m : JetLeg) (q : Q[Γ]) :
    let s := infraredScale D.shell k
    (∑' x : {x : ℤ × ℤ // (x : Q[Γ]) = q},
      ‖finiteVolumeBBFLiftedUnitPairing D τ g s cg (l, x.val) (m, 0)‖ *
        jetKernelOneStepLineWeight w s x.val) = hmsosSampledShell_unitImageEnvelope Γ g s cg w l m q := by
  intro s
  rw [imageFiber_tsum Γ q (fun x =>
    ‖finiteVolumeBBFLiftedUnitPairing D τ g s cg (l, x) (m, 0)‖ * jetKernelOneStepLineWeight w s x)]
  simpa only [finiteVolumeBBFLiftedUnitPairing, sub_zero] using
    (hmsosSampledShell_unitImageEnvelope_eq_tsum Γ D k w cg hcg τ hτ g l m q).symm

private theorem affine_fiber_tsum
    {X Q : Type*} [AddCommGroup X] [AddCommGroup Q]
    (π : X →+ Q) (f : X → ℝ) (x : X) (q : Q) :
    (∑' t : {t : X // π t = q}, f (x + t.val)) =
      (∑' t : {t : X // π t = π x + q}, f t.val) := by
  let eq := (Equiv.addLeft x).subtypeEquiv
    (p := fun t => π t = q) (q := fun t => π t = π x + q)
    (fun t => by
      change _ ↔ π (x + t) = _
      rw [map_add]
      exact ⟨congrArg (π x + ·), add_left_cancel⟩)
  exact eq.tsum_eq (fun t => f t.val)

private theorem affine_neg_fiber_tsum
    {X Q : Type*} [AddCommGroup X] [AddCommGroup Q]
    (π : X →+ Q) (f : X → ℝ) (x : X) (q : Q) :
    (∑' t : {t : X // π t = q}, f (x - t.val)) =
      (∑' t : {t : X // π t = π x - q}, f t.val) := by
  let eq := (Equiv.subLeft x).subtypeEquiv
    (p := fun t => π t = q) (q := fun t => π t = π x - q)
    (fun t => by
      change _ ↔ π (x - t) = _
      rw [map_sub]
      refine ⟨congrArg (π x - ·), ?_⟩
      intro h
      simpa only [sub_sub_cancel] using congrArg (π x - ·) h)
  exact eq.tsum_eq (fun t => f t.val)

/-- Each selected parent row spends one lattice area factor on its quotient
fibre. The black-child and white-child orientations use the two affine
displacements of the same anchored planar line. -/
theorem jetKernelOneStepParentRow_fiber_tsum_le
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (w s P : ℝ) (Γ : AddSubgroup (ℤ × ℤ))
    (hp : ∀ l m u, (∑' z : {z : ℤ × ℤ // (z : Q[Γ]) = u},
      ‖g (l, z.val) (m, 0)‖ * jetKernelOneStepLineWeight w s z.val) ≤ P)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (v : {i : Fin (r + 1) // i ≠ root}) (u : Q[Γ]) :
    (∑' t : {t : ℤ × ℤ // (t : Q[Γ]) = u}, jetKernelOneStepParentRow a g w s root pivot h y v t.val) ≤
      s ^ 2 * P := by
  let b := jetKernelOneStepParentBlackSlot a h root v
  let white := jetKernelOneStepParentWhiteSlot a h root v
  let l := jetKernelOneStepRelativeOccurrence a pivot y b
  let m := jetKernelOneStepRelativeOccurrence a pivot y white
  let f (z : ℤ × ℤ) := ‖g (l.1, z) (m.1, 0)‖ * jetKernelOneStepLineWeight w s z
  have hmove (x y : ℤ × ℤ) : g (l.1, x) (m.1, y) = g (l.1, x - y) (m.1, 0) := by
    simpa only [← sub_eq_add_neg, sub_self] using (ht (-y) (l.1, x) (m.1, y)).symm
  change (∑' t : {t : ℤ × ℤ // (t : Q[Γ]) = u},
      s ^ 2 * (‖g (l.1, l.2 + if a.owner b = v.val then t.val else 0)
        (m.1, m.2 + if a.owner b = v.val then 0 else t.val)‖ *
        jetKernelOneStepLineWeight w s
          ((l.2 + if a.owner b = v.val then t.val else 0) -
            (m.2 + if a.owner b = v.val then 0 else t.val)))) ≤ _
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
  by_cases hb : a.owner b = v.val
  · simp only [hb, ite_true, add_zero]
    calc
      _ = ∑' t : {t : ℤ × ℤ // (t : Q[Γ]) = u}, f ((l.2 - m.2) + t.val) := by
        apply tsum_congr
        intro t
        rw [hmove (l.2 + t.val) m.2, add_sub_right_comm]
      _ ≤ _ := (affine_fiber_tsum (QuotientAddGroup.mk' Γ) f (l.2 - m.2) u).le.trans
        (hp l.1 m.1 _)
  · simp only [hb, ite_false, add_zero]
    calc
      _ = ∑' t : {t : ℤ × ℤ // (t : Q[Γ]) = u}, f ((l.2 - m.2) - t.val) := by
        apply tsum_congr
        intro t
        rw [hmove l.2 (m.2 + t.val), sub_add_eq_sub_sub]
      _ ≤ _ := (affine_neg_fiber_tsum (QuotientAddGroup.mk' Γ) f (l.2 - m.2) u).le.trans
        (hp l.1 m.1 _)

end TiltedIsing.Impl.RG
