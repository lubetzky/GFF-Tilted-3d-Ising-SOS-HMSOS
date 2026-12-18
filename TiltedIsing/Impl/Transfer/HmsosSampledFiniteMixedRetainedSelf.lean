-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedRetainedIndex

/-! # The contracted unary order on the retained colour index -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

private theorem sampledCanonicalSelf_datum_injective :
    Function.Injective JetKernelOneStepCanonicalSelfIndex.datum := by
  intro x y h
  obtain ⟨f, ⟨c, hc⟩, S, b⟩ := x
  obtain ⟨g, ⟨d, hd⟩, T, a⟩ := y
  have hfg : f = g := congrArg (fun D : JetKernelOneStepColorDatum 1 => D.degree 0) h
  subst g
  have hcd' : f - c = f - d :=
    congrArg (fun D : JetKernelOneStepColorDatum 1 => D.retained 0) h
  have hcd : c = d := by
    have h₁ := Finset.mem_range.mp hc
    have h₂ := Finset.mem_range.mp hd
    omega
  subst d
  let pack (D : JetKernelOneStepColorDatum 1) :
      Σ f : Fin 1 → ℕ, Σ e : Fin 1 → ℕ, JetKernelOneStepSelections (fun i => f i + 2) e :=
    ⟨D.degree, D.retained, D.selection⟩
  have hOuter : (⟨fun _ => f - c, S⟩ :
      Σ e : Fin 1 → ℕ, JetKernelOneStepSelections (fun _ => f + 2) e) =
      ⟨fun _ => f - c, T⟩ :=
    eq_of_heq (Sigma.mk.inj_iff.mp (congrArg pack h)).2
  have hS : S = T := eq_of_heq (Sigma.mk.inj_iff.mp hOuter).2
  subst T
  let colors (D : JetKernelOneStepColorDatum 1) :
      Σ f : Fin 1 → ℕ, (i : Fin 1) → Fin (f i + 2) → Bool :=
    ⟨D.degree, D.color⟩
  have hb : b = a := Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg colors h)).2)
  subst a
  rfl

private theorem sampledCanonicalSelf_datum_exists
    (D : JetKernelOneStepColorDatum 1) (hD : 0 < D.pairs) :
    ∃ z : JetKernelOneStepCanonicalSelfIndex, z.datum = D := by
  obtain ⟨hr, f, e, S, b, hbal, hn, he⟩ := D
  have hf : f = fun _ => f 0 := funext fun i => congrArg f (Fin.eq_zero i)
  have he' : e = fun _ => e 0 := funext fun i => congrArg e (Fin.eq_zero i)
  generalize hf₀ : f 0 = x at hf
  generalize he₀ : e 0 = y at he'
  subst f
  subst e
  let D : JetKernelOneStepColorDatum 1 := ⟨hr, fun _ => x, fun _ => y, S, b, hbal, hn, he⟩
  have ht := D.total_degree
  have hn' := D.external_eq
  simp only [Fin.sum_univ_one] at ht hn'
  have hpos : 0 < D.pairs := hD
  have hle : y ≤ x := by
    have ht' : x + 2 = D.pairs + D.pairs + D.external := ht
    have hy : D.external = y := hn'
    omega
  let c : {c // c ∈ Finset.range (x + 1)} :=
    ⟨x - y, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))⟩
  have hy : x - c.val = y := Nat.sub_sub_self hle
  let F (n : ℕ) := Σ S : JetKernelOneStepSelections (fun _ : Fin 1 => x + 2) (fun _ => n),
    JetKernelOneStepColorFiber (fun _ => x) (fun _ => n) S
  let v : F y := ⟨S, b, hbal, hn, he⟩
  let u : F (x - c.val) := Eq.mp (congrArg F hy.symm) v
  refine ⟨⟨x, c, u.1, u.2⟩, ?_⟩
  have htransport (m n : ℕ) (h : m = n) (w : F n) :
      (let v : F m := Eq.mp (congrArg F h.symm) w
       jetKernelOneStepDatumOfFiber hr (fun _ => x) (fun _ => m) v.1 v.2) =
        jetKernelOneStepDatumOfFiber hr (fun _ => x) (fun _ => n) w.1 w.2 := by
    cases h
    rfl
  exact htransport _ _ hy v

private noncomputable def sampledCanonicalSelf_boundedEquiv (d n : ℕ) :
    {z : JetKernelOneStepCanonicalSelfIndex //
      (∀ i, z.datum.degree i + 2 ≤ 2 * d) ∧ z.datum.external = n} ≃
    {D : {D : JetKernelOneStepColorDatum 1 //
      (∀ i, D.degree i + 2 ≤ 2 * d) ∧ D.external = n} // 0 < D.val.pairs} := by
  let T := {z : JetKernelOneStepCanonicalSelfIndex //
    (∀ i, z.datum.degree i + 2 ≤ 2 * d) ∧ z.datum.external = n}
  let S := {D : {D : JetKernelOneStepColorDatum 1 //
    (∀ i, D.degree i + 2 ≤ 2 * d) ∧ D.external = n} // 0 < D.val.pairs}
  let f : T → S := fun z => ⟨⟨z.val.datum, z.property⟩, z.val.pairs_pos⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (sampledCanonicalSelf_datum_injective
        (congrArg (fun z : S => z.val.val) h))
    · intro z
      obtain ⟨a, ha⟩ := sampledCanonicalSelf_datum_exists z.val.val z.property
      have hdegree := z.val.property
      rw [← ha] at hdegree
      exact ⟨⟨a, hdegree⟩, Subtype.ext (Subtype.ext ha)⟩
  exact Equiv.ofBijective f hf

/-- The finite contracted unary indices are exactly the retained colour
indices with a positive fast pair count. This excludes precisely the
pairless carry from the unary order (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
noncomputable def hmsosSampledShell_retainedSelfIndexEquiv (d n : ℕ) :
    {c : HmsosSampledShellRetainedColorIndex d 1 n //
      0 < (hmsosSampledShell_retainedColorDatumEquiv (by omega) d n c).val.pairs} ≃
    {z : JetKernelOneStepCanonicalSelfIndex //
      (∀ i, z.datum.degree i + 2 ≤ 2 * d) ∧ z.datum.external = n} :=
  let e := hmsosSampledShell_retainedColorDatumEquiv (r := 1) (by omega) d n
  (e.subtypeEquiv (fun _ => Iff.rfl)).trans (sampledCanonicalSelf_boundedEquiv d n).symm

/-- Decoding the finite contracted unary index preserves the exact
canonical colour datum. -/
theorem hmsosSampledShell_retainedSelfIndexEquiv_datum (d n : ℕ)
    (c : {c : HmsosSampledShellRetainedColorIndex d 1 n //
      0 < (hmsosSampledShell_retainedColorDatumEquiv (by omega) d n c).val.pairs}) :
    (hmsosSampledShell_retainedSelfIndexEquiv d n c).val.datum =
      (hmsosSampledShell_retainedColorDatumEquiv (by omega) d n c.val).val := by
  let S := {D : {D : JetKernelOneStepColorDatum 1 //
    (∀ i, D.degree i + 2 ≤ 2 * d) ∧ D.external = n} // 0 < D.val.pairs}
  let e := hmsosSampledShell_retainedColorDatumEquiv (r := 1) (by omega) d n
  let u : S := ⟨e c.val, c.property⟩
  exact congrArg (fun z : S => z.val.val) ((sampledCanonicalSelf_boundedEquiv d n).apply_symm_apply u)

/-- The signed unary order consists of the complete-word carry and
the same finite retained-colour sum as the branching order, with
at least one contracted pair (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_planarRawSelfOrder_difference_retainedIndex
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V U : SourceRGRawKernel)
    (d n : ℕ) (hn : n ≤ 2 * d) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    let e := hmsosSampledShell_retainedColorDatumEquiv (r := 1) (by omega) d n
    let f (c : {c : HmsosSampledShellRetainedColorIndex d 1 n // 0 < (e c).val.pairs})
        (B : SourceRGRawKernel) :=
      sourceRGRawColorContraction g 1 (e c.val).val (fun _ => B) n α x
    hmsosSampledShell_planarRawOrder g (hmsosSampledShell_degreeRestrictedRaw d V) 0 n α x -
      hmsosSampledShell_planarRawOrder g (hmsosSampledShell_degreeRestrictedRaw d U) 0 n α x =
      (V n α x - U n α x) + ∑ c, (f c V - f c U) := by
  intro e f
  let E := hmsosSampledShell_retainedSelfIndexEquiv d n
  have hsum (B : SourceRGRawKernel) :
      hmsosSampledShell_planarRawOrder g (hmsosSampledShell_degreeRestrictedRaw d B) 0 n α x =
        B n α x + ∑ c, f c B := by
    rw [hmsosSampledShell_planarRawSelfOrder_degreeRestricted g B d n hn α x]
    apply congrArg (B n α x + ·)
    let F (z : {z : JetKernelOneStepCanonicalSelfIndex //
        (∀ i, z.datum.degree i + 2 ≤ 2 * d) ∧ z.datum.external = n}) :=
      sourceRGRawColorContraction g 1 z.val.datum (fun _ => B) n α x
    calc
      _ = ∑' c, F (E c) := (E.tsum_eq F).symm
      _ = ∑' c, f c B := tsum_congr fun c => congrArg
        (fun z => sourceRGRawColorContraction g 1 z (fun _ => B) n α x)
        (hmsosSampledShell_retainedSelfIndexEquiv_datum d n c)
      _ = _ := tsum_fintype _
  rw [hsum V, hsum U, Finset.sum_sub_distrib, add_sub_add_comm]

end TiltedIsing.Impl.Transfer

end
