-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMaskPresentable
import Mathlib.Tactic

/-! # Spanning of the staged presentation 

Proof of `Packet9StagedMaskPresentable` and hence of `Packet9StagedPresentationSpans H` for every
`H`, from the Dedekind spanning of the jets (`FiniteWindowStagedMaskPresentable`).

* `maskWordMap`: the multilinear map sending the jets of the legs to the coordinates of their
 wedge product (plain words, no Haar area, no conservation);
* `diracTerm_value`: the value of a Dirac term is this map at the jets at the position of the
 kernel;
* `multilinear_mem_of_forall_mem_span`: a multilinear map with values in a subspace on all tuples
 from sets `Y_l` has values in it on all tuples from `span Y_l`;
* `basis_eq_ιMulti`: `basis S` is the wedge of the generators of `S` in increasing order;
* `packet9StagedMaskPresentable`, `packet9StagedPresentationSpans`, `stagedSeminormOf`,
 `exists_stagedSeminorm_unconditional`: the conclusions. -/

@[expose] public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- `basis S` is the wedge of the generators of `S` in increasing order. -/
theorem basis_eq_ιMulti {m : ℕ} (S : Finset (Fin (4 * m))) :
    basis m S = ExteriorAlgebra.ιMulti ℂ S.card
      (fun l => (Pi.single (S.orderEmbOfFin rfl l) (1 : ℂ) : Gen m)) := by
  change (Pi.basisFun ℂ (Fin (4 * m))).ExteriorAlgebra S = _
  rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (4 * m))) (n := S.card) rfl,
    ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  congr 1
  funext l
  simp [Pi.basisFun_apply]

/-- Every `φ`-block generator is `phiIdx a p`. -/
theorem exists_phiIdx {m : ℕ} (i : Fin (4 * m)) (hi : InPhiBlock i) :
    ∃ (a : Fin m) (p : Bool), phiIdx a p = i := by
  refine ⟨⟨i.val / 2, by unfold InPhiBlock at hi; omega⟩, decide (i.val % 2 = 1), ?_⟩
  apply Fin.ext
  unfold phiIdx
  by_cases h : i.val % 2 = 1 <;> simp [h] <;> omega

/-- A multilinear map with values in a subspace on all tuples from sets `Y l` has values in it on
all tuples from the spans of the sets. -/
theorem multilinear_mem_of_forall_mem_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
    (Ψ : MultilinearMap ℂ (fun _ : ι => V) M) (Y : ι → Set V) (B : Submodule ℂ M)
    (hY : ∀ v : ι → V, (∀ l, v l ∈ Y l) → Ψ v ∈ B) :
    ∀ v : ι → V, (∀ l, v l ∈ Submodule.span ℂ (Y l)) → Ψ v ∈ B := by
  have key : ∀ s : Finset ι, ∀ v : ι → V, (∀ l, l ∈ s → v l ∈ Submodule.span ℂ (Y l)) →
      (∀ l, l ∉ s → v l ∈ Y l) → Ψ v ∈ B := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro v _ h
      exact hY v fun l => h l (by simp)
    | insert a s ha ih =>
      intro v hs ht
      have hle : Submodule.span ℂ (Y a) ≤ B.comap (Ψ.toLinearMap v a) := by
        refine Submodule.span_le.2 fun x hx => ?_
        change Ψ.toLinearMap v a x ∈ B
        rw [MultilinearMap.toLinearMap_apply]
        refine ih (Function.update v a x) ?_ ?_
        · intro l hl
          have hla : l ≠ a := fun h => ha (h ▸ hl)
          rw [Function.update_of_ne hla]
          exact hs l (Finset.mem_insert_of_mem hl)
        · intro l hl
          by_cases hla : l = a
          · subst hla
            rw [Function.update_self]
            exact hx
          · rw [Function.update_of_ne hla]
            exact ht l (by simp [hla, hl])
      have h2 := hle (hs a (Finset.mem_insert_self a s))
      rw [Submodule.mem_comap, MultilinearMap.toLinearMap_apply, Function.update_eq_self] at h2
      exact h2
  intro v hv
  exact key Finset.univ v (fun l _ => hv l) (fun l hl => absurd (Finset.mem_univ l) hl)

/-- The exact presentations form a subspace. -/
def presentableSubmodule (w : Window) : Submodule ℂ (PreparedCoords w) where
  carrier := {x | ∃ l : List (StagedTerm w), stagedListValue l = x}
  add_mem' := by
    rintro x y ⟨l₁, h₁⟩ ⟨l₂, h₂⟩
    exact ⟨l₁ ++ l₂, by rw [stagedListValue_append, h₁, h₂]⟩
  zero_mem' := ⟨[], by simp [stagedListValue]⟩
  smul_mem' := by
    rintro c x ⟨l, hl⟩
    exact ⟨l.map (StagedTerm.scale c), by rw [stagedListValue_scale, hl]⟩

/-- The coordinates of the wedge product of the leg vectors (plain word, no Haar area, no
conservation clause). -/
def maskWordMap (w : Window) (f : ℕ) :
    MultilinearMap ℂ (fun _ : Fin f => Gen (irDim (packet7InitialRadius w.D) w.L))
      (PreparedCoords w) :=
  (LinearMap.pi fun S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)) =>
      (basis _).coord S).compMultilinearMap (ExteriorAlgebra.ιMulti ℂ f).toMultilinearMap

theorem maskWordMap_apply (w : Window) (f : ℕ)
    (v : Fin f → Gen (irDim (packet7InitialRadius w.D) w.L))
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    maskWordMap w f v S = (basis _).coord S (ExteriorAlgebra.ιMulti ℂ f v) := by
  simp [maskWordMap]

/-- The presentation term of a Dirac kernel of mass `1` at `y`, with coefficient `η`. -/
def diracTerm (w : Window) (f : ℕ) (h2 : 2 ≤ f) (hf : Even f) (β : Fin f → Bool × Bool)
    (y : Pos f 0) (η : ℂ) : StagedTerm w where
  f := f
  two_le := h2
  even_f := hf
  β := β
  dirs := fun _ => []
  kernel := VectorMeasure.dirac y 1
  coeff := η
  dirs_len := fun _ => by simp
  finite_variation := inferInstance

theorem integral_dirac_stagedWedge (w : Window) (f : ℕ) (β : Fin f → Bool × Bool) (y : Pos f 0)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    ∫ᵛ y_1 : Pos f 0, (basis _).coord S (ExteriorAlgebra.ιMulti ℂ f
        (fun l => stagedJet w (β l) [] (y_1 (Sum.inl l))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.dirac y (1 : ℂ)] =
      (basis _).coord S (ExteriorAlgebra.ιMulti ℂ f (fun l => stagedJet w (β l) [] (y (Sum.inl l)))) := by
  rw [VectorMeasure.integral_dirac]
  simp

/-- The coordinates of a Dirac term: `η` times the coordinates of the wedge of the jets at `y`
(PROVEN). -/
theorem diracTerm_value (w : Window) (f : ℕ) (h2 : 2 ≤ f) (hf : Even f)
    (β : Fin f → Bool × Bool) (y : Pos f 0) (η : ℂ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    (diracTerm w f h2 hf β y η).value S = η * (basis _).coord S (ExteriorAlgebra.ιMulti ℂ f
      (fun l => stagedJet w (β l) [] (y (Sum.inl l)))) :=
  congrArg (η * ·) (integral_dirac_stagedWedge w f β y S)

/-- Fourier inversion on the mask: every `φ`-block monomial of even degree `≥ 2` is the
exact value of a finite presentation by Dirac kernels (plain words, no conservation clause). -/
theorem packet9StagedMaskPresentable : Packet9StagedMaskPresentable := by
  classical
  intro w S hS
  obtain ⟨hne, hphi, heven⟩ := hS
  have hf2 : 2 ≤ S.card := by
    obtain ⟨k, hk⟩ := heven
    have := Finset.card_pos.2 hne
    omega
  have hT : 0 < packet7InitialRadius w.D / 2 * w.L :=
    mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  have ha : ((Real.sqrt ((packet7InitialRadius w.D / 2) ^ 3 *
      (packet7C3Parameters w.D).sqrtDisc) : ℂ))⁻¹ ≠ 0 := by
    have h1 := packet7InitialRadius_half_pos w.D
    have h2 := (packet7C3Parameters w.D).sqrtDisc_pos
    have h3 : 0 < (packet7InitialRadius w.D / 2) ^ 3 * (packet7C3Parameters w.D).sqrtDisc := by
      positivity
    exact inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h3).ne')
  let g : Fin S.card → Fin (4 * irDim (packet7InitialRadius w.D) w.L) :=
    fun l => S.orderEmbOfFin rfl l
  have hgS : ∀ l, g l ∈ S := fun l => S.orderEmbOfFin_mem rfl l
  have hleg : ∀ l, ∃ β : Bool × Bool,
      (Pi.single (g l) (1 : ℂ) : Gen (irDim (packet7InitialRadius w.D) w.L)) ∈
        Submodule.span ℂ (Set.range fun x : ℝ × ℝ => stagedJet w β [] x) := by
    intro l
    obtain ⟨b, p, hbp⟩ := exists_phiIdx (g l) (hphi _ (hgS l))
    refine ⟨(decide (((irEquiv (packet7InitialRadius w.D) w.L).symm b).2 = 1), !p), ?_⟩
    have h := occurrenceJet_basis_mem_span (packet7InitialRadius w.D) w.L
      (packet7InitialRadius w.D / 2 * w.L) hT _ ha
      (decide (((irEquiv (packet7InitialRadius w.D) w.L).symm b).2 = 1), !p)
      ((irEquiv (packet7InitialRadius w.D) w.L).symm b) rfl
    simp only [Equiv.apply_symm_apply, Bool.not_not, hbp] at h
    exact h
  choose β hβ using hleg
  have hY : ∀ v : Fin S.card → Gen (irDim (packet7InitialRadius w.D) w.L),
      (∀ l, v l ∈ Set.range fun x : ℝ × ℝ => stagedJet w (β l) [] x) →
      maskWordMap w S.card v ∈ presentableSubmodule w := by
    intro v hv
    choose x hx using hv
    let y : Pos S.card 0 := Sum.elim x (fun i => i.elim0)
    refine ⟨[diracTerm w S.card hf2 heven β y 1], ?_⟩
    funext S'
    have hyx : (fun l => stagedJet w (β l) [] (y (Sum.inl l))) = v := funext fun l => hx l
    simp only [stagedListValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    rw [diracTerm_value, hyx, one_mul, maskWordMap_apply]
  have hmem := multilinear_mem_of_forall_mem_span (maskWordMap w S.card) _
    (presentableSubmodule w) hY (fun l => Pi.single (g l) 1) hβ
  have hval : maskWordMap w S.card (fun l => Pi.single (g l) 1) =
      (Pi.single S 1 : PreparedCoords w) := by
    funext S'
    rw [maskWordMap_apply]
    have hb : ExteriorAlgebra.ιMulti ℂ S.card (fun l => (Pi.single (g l) (1 : ℂ) :
        Gen (irDim (packet7InitialRadius w.D) w.L))) = basis _ S := (basis_eq_ιMulti S).symm
    rw [hb]
    by_cases hSS : S' = S
    · subst hSS
      simp
    · have h0 : (basis _).coord S' (basis _ S) = 0 := by
        simp [Module.Basis.coord_apply, Module.Basis.repr_self, Ne.symm hSS]
      simp [h0, hSS]
  rw [hval] at hmem
  exact hmem

/-- The spanning hypothesis holds for every field unit. -/
theorem packet9StagedPresentationSpans (H : ℝ) : Packet9StagedPresentationSpans H :=
  packet9StagedPresentationSpans_of_maskPresentable packet9StagedMaskPresentable H

/-- The staged seminorm, with no spanning hypothesis. -/
def stagedSeminormOf (w : Window) (H : ℝ) (j : ℕ) : Seminorm ℂ (PreparedCoords w) :=
  stagedSeminorm w H j (fun y => packet9StagedPresentationSpans H w j y)

theorem stagedSeminormOf_apply (w : Window) (H : ℝ) (j : ℕ) (y : PreparedCoords w) :
    stagedSeminormOf w H j y = (stagedNuExt w H j (stagedLowModeProjection w y)).toReal :=
  rfl

/-- The stage-indexed staged seminorms exist for every field unit, with no spanning hypothesis:
this fills the `ν` slot of `Packet9StagedJetEstimates`. -/
theorem exists_stagedSeminorm_unconditional (H : ℝ) :
    ∃ ν : ∀ w : Window, ℕ → Seminorm ℂ (PreparedCoords w),
      ∀ w j y, ν w j y = (stagedNuExt w H j (stagedLowModeProjection w y)).toReal :=
  exists_stagedSeminorm (packet9StagedPresentationSpans H)

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
