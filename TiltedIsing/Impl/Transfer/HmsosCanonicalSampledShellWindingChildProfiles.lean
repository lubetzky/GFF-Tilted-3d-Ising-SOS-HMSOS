-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingFibres
public import TiltedIsing.Impl.RG.JetKernelNorm
import Mathlib.Tactic

/-! # Ordinary and marked endpoint profiles on the winding lift fibres -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- Weight each complete child with its absolute positions and the fixed
source positions allocated to it. Ordinary child profiles can be evaluated
at their relative word. A marked profile retains its absolute anchor. -/
@[expose] noncomputable def hmsosSampledShell_windingChildProfile
    {f m : ℕ} (κ s : ℝ) (src : Fin m → ℤ × ℤ)
    (K : (Fin f → JetLeg) → (Fin f → ℤ × ℤ) → ℂ)
    (z : Fin f → JetLeg × (ℤ × ℤ)) (t : ℤ × ℤ) : ℝ :=
  let x := fun j => (z j).2 + t
  ‖K (Prod.fst ∘ z) x‖ * jetPositionWeight κ s (Fin.append src x)

/-- On a complete occurrence table the endpoint product separates at
the marked vertices. Only their profiles require an absolute anchor
sum. The signed ordinary kernel here is in the physical leg gauge
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_windingEndpoint_eq_childProfiles
    {r n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) n)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (pins : Finset (Fin (r + 1))) (m : Fin (r + 1) → ℕ) (κ s : ℝ)
    (src : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hZero : ∀ i ∉ pins, m i = 0)
    (hOrd : ∀ i ∉ pins, ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖) :
    let P := (i : Fin (r + 1)) → {z : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (z (pivot i)).2 = 0}
    let profile (p : P) (i : Fin (r + 1)) :=
      hmsosSampledShell_windingChildProfile κ s (src i) (K i) (p i).val
    ∀ (p : P) (x : Fin (r + 1) → ℤ × ℤ),
    let y := (hmsosSampledShell_absoluteOccurrenceEquiv a pivot).symm (p, x)
    let word (i : Fin (r + 1)) (j : Fin (a.words i).length) := y ((a.words i).get j)
    let endpoint := ∏ i, K i (Prod.fst ∘ word i) (Prod.snd ∘ word i)
    ‖endpoint‖ * (∏ i, jetPositionWeight κ s (Fin.append (src i) (Prod.snd ∘ word i))) =
      (∏ i ∈ Finset.univ \ pins, profile p i 0) * ∏ i : pins, profile p i.val (x i.val) := by
  classical
  intro P profile p x y word endpoint
  have hword (i : Fin (r + 1)) (j : Fin (a.words i).length) :
      word i j = (((p i).val j).1, ((p i).val j).2 + x i) := by
    let z (i : Fin (r + 1)) (j : Fin (a.words i).length) :=
      (((p i).val j).1, ((p i).val j).2 + x i)
    change (jetKernelOneStepWordEquiv a _)
      ((jetKernelOneStepWordEquiv a _).symm z) i j = z i j
    rw [Equiv.apply_symm_apply]
  have hordinary (i : Fin (r + 1)) (hi : i ∉ pins) : profile p i (x i) = profile p i 0 := by
    have hn := hZero i hi
    have hp {l : ℕ} (n : ℕ) (hn : n = 0) (t : Fin n → ℤ × ℤ)
        (z : Fin l → ℤ × ℤ) (x : ℤ × ℤ) :
        jetPositionWeight κ s (Fin.append t (fun j => z j + x)) =
          jetPositionWeight κ s (Fin.append t z) := by
      subst n
      have he : Fin.append t (fun j => z j + x) = fun j => (Fin.append t z) j + x := by
        funext j
        exact Fin.addCases (fun j => j.elim0) (fun j => by simp only [Fin.append_right]) j
      simp only [he, jetPositionWeight, jetPositionDiameter_translate]
    dsimp only [profile, hmsosSampledShell_windingChildProfile]
    simp only [add_zero]
    rw [hOrd i hi, hp (m i) hn]
  rw [show ‖endpoint‖ =
    ∏ i, ‖K i (Prod.fst ∘ word i) (Prod.snd ∘ word i)‖ from norm_prod _ _,
    ← Finset.prod_mul_distrib]
  have hP : (∏ i, ‖K i (Prod.fst ∘ word i) (Prod.snd ∘ word i)‖ *
      jetPositionWeight κ s (Fin.append (src i) (Prod.snd ∘ word i))) =
        ∏ i, profile p i (x i) := by
    apply Finset.prod_congr rfl
    intro i _
    have h₁ : Prod.fst ∘ word i = Prod.fst ∘ (p i).val := by
      funext j
      have hj := congrArg (fun z : JetLeg × (ℤ × ℤ) => z.1) (hword i j)
      exact hj
    have h₂ : Prod.snd ∘ word i = fun j => ((p i).val j).2 + x i :=
      funext fun j => congrArg Prod.snd (hword i j)
    rw [h₁, h₂]
    rfl
  rw [hP, ← Finset.prod_sdiff (Finset.subset_univ pins)]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => hordinary i (Finset.mem_sdiff.mp hi).2
  · exact (Finset.prod_coe_sort pins _).symm

end TiltedIsing.Impl.Transfer

end
