-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationExternalPartition
import Mathlib.Tactic

/-! # Occurrence support in the joint exterior algebra

Theorem 5.10 [`thm:truncated_expectation_bound`]; the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. These support lemmas build the occurrence
carrier needed by the external-valued independence theorem. The carrier
contains all external generators and the specified integrated generators;
it imposes no parity or colour-balance restriction on integrated subwords.
-/

public section

open Classical

namespace TiltedIsing.Impl.RG

open Grassmann

theorem gaussianExternalWordsOn_inl {n d : ℕ} (S : Set (Fin n))
    {F : Algebra n} (hF : F ∈ Submodule.span ℂ (gaussianColourWordsOn S)) :
    ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) F ∈
      Submodule.span ℂ (gaussianExternalWordsOn S) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨r, s, b, w, hb, hw, rfl⟩ := hF
    have h := Submodule.subset_span (R := ℂ) (s := gaussianExternalWordsOn (d := d) S)
      ⟨r, s, 0, b, w, Fin.elim0, hb, hw, rfl⟩
    simpa [gaussianExternalWord] using h
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul c x _ hx => simpa only [map_smul] using Submodule.smul_mem _ c hx

theorem gaussianExternalWordsOn_external_generator {n d : ℕ} (S : Set (Fin n))
    (e : GeneratorSpace d) :
    ExteriorAlgebra.ι ℂ ((0 : GeneratorSpace n), e) ∈
      Submodule.span ℂ (gaussianExternalWordsOn S) := by
  have h := Submodule.subset_span (R := ℂ) (s := gaussianExternalWordsOn (d := d) S)
    ⟨0, 0, 1, Fin.elim0, Fin.elim0, (fun _ => e),
      (fun i => i.elim0), (fun i => i.elim0), rfl⟩
  simpa [gaussianExternalWord, gaussianColourWord, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.map_apply_ι] using h

/-- A joint generator is supported whenever its actual integrated insertion
is supported. The external part is unrestricted. -/
theorem gaussianExternalWordsOn_joint_generator {n d : ℕ} (S : Set (Fin n))
    (v : GeneratorSpace n × GeneratorSpace d)
    (hv : ExteriorAlgebra.ι ℂ v.1 ∈ Submodule.span ℂ (gaussianColourWordsOn S)) :
    ExteriorAlgebra.ι ℂ v ∈ Submodule.span ℂ (gaussianExternalWordsOn S) := by
  have hv' := gaussianExternalWordsOn_inl (d := d) S hv
  have he := gaussianExternalWordsOn_external_generator S v.2
  have hdecomp : ExteriorAlgebra.ι ℂ v =
      ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))
        (ExteriorAlgebra.ι ℂ v.1) + ExteriorAlgebra.ι ℂ ((0 : GeneratorSpace n), v.2) := by
    rw [ExteriorAlgebra.map_apply_ι, ← map_add]
    congr 1
    ext <;> simp
  rw [hdecomp]
  exact Submodule.add_mem _ hv' he

/-- Arbitrarily interleaved complete vertex words have joint support as
soon as each integrated generator has its declared occurrence support. -/
theorem gaussianExternalWordsOn_monomial {n d r : ℕ} (S : Set (Fin n))
    (v : Fin r → (GeneratorSpace n × GeneratorSpace d))
    (hv : ∀ i, ExteriorAlgebra.ι ℂ (v i).1 ∈ Submodule.span ℂ (gaussianColourWordsOn S)) :
    ExteriorAlgebra.ιMulti ℂ r v ∈ Submodule.span ℂ (gaussianExternalWordsOn S) := by
  induction r with
  | zero => simpa using gaussianExternalWordsOn_one (d := d) S
  | succ r ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    exact gaussianExternalWordsOn_mul S (gaussianExternalWordsOn_joint_generator S _ (hv 0))
      (ih (fun i => v i.succ) (fun i => hv i.succ))

/-- No insertions are lost by the separated-word reduction. -/
theorem gaussianExternalWordsOn_univ_span (n d : ℕ) :
    Submodule.span ℂ (gaussianExternalWordsOn (n := n) (d := d) Set.univ) = ⊤ := by
  have hi (z : GeneratorSpace n) :
      ExteriorAlgebra.ι ℂ z ∈ Submodule.span ℂ (gaussianColourWordsOn Set.univ) := by
    have he : gaussianColourWordsOn (N := n) Set.univ = gaussianColourWords n := by
      ext F
      constructor
      · rintro ⟨r, s, b, w, _, _, rfl⟩
        exact ⟨⟨r, s, b, w⟩, rfl⟩
      · rintro ⟨⟨r, s, b, w⟩, rfl⟩
        exact ⟨r, s, b, w, (fun _ => trivial), (fun _ => trivial), rfl⟩
    rw [he, gaussianColourWords_span]
    trivial
  apply top_unique
  intro F hFtop
  clear hFtop
  induction F using ExteriorAlgebra.induction with
  | algebraMap c =>
    simpa only [Algebra.smul_def, mul_one] using
      Submodule.smul_mem _ c (gaussianExternalWordsOn_one (d := d) (n := n) Set.univ)
  | ι v => exact gaussianExternalWordsOn_joint_generator Set.univ v (hi v.1)
  | mul F G hF hG => exact gaussianExternalWordsOn_mul Set.univ hF hG
  | add F G hF hG => exact Submodule.add_mem _ hF hG

end TiltedIsing.Impl.RG
