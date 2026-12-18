-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Uniform summation with finite embeddings into changing carriers -/

public section
open Classical Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

/-- The image of a finite planar subset under an embedding defined on
a larger common chart. -/
@[expose] noncomputable def torusFirstTreesImageInChart {I J : Type*} (S W : Finset I)
    (hSW : S ⊆ W) (e : ↥W ↪ J) : Finset J :=
  S.attach.map ⟨fun i : ↥S => e ⟨i.val, hSW i.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : ↥W => x.val) (e.injective h))⟩

private theorem sum_imageInChart {I J E : Type*} [AddCommMonoid E]
    (S W : Finset I) (hSW : S ⊆ W) (e : ↥W ↪ J) (f : J → E) :
    ∑ j ∈ torusFirstTreesImageInChart S W hSW e, f j =
      ∑ i ∈ S.attach, f (e ⟨i.val,hSW i.property⟩) := by
  rw [torusFirstTreesImageInChart,Finset.sum_map]
  rfl

private theorem imageInChart_disjoint {I J : Type*} (S B W : Finset I)
    (hSW : S ⊆ W) (hBW : B ⊆ W) (e : ↥W ↪ J) (hSB : Disjoint S B) :
    Disjoint (torusFirstTreesImageInChart S W hSW e)
      (torusFirstTreesImageInChart B W hBW e) := by
  rw [Finset.disjoint_left]
  intro j hjS hjB
  unfold torusFirstTreesImageInChart at hjS hjB
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hjS
  obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hjB
  have hh : (e ⟨k.val,hBW k.property⟩) = e ⟨i.val,hSW i.property⟩ := hk
  have he : k.val = i.val := congrArg Subtype.val (e.injective hh)
  exact Finset.disjoint_left.mp hSB i.property (he ▸ k.property)

/-- An exhaustion by injective finite embeddings gives uniform
Tannery convergence even when the entire torus indexing set changes.
Uniform absolute tails on every enlarged chart also bound the planar
tail, by taking finite subseries of the exact local limits. -/
theorem torusFirstTrees_tannery_of_injectiveTruncations
    {I Y : Type*} {J : ℕ → Type*} {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ∀ n, Y → J n → E) (g : Y → I → E)
    (hsum : ∀ᶠ n : ℕ in atTop, ∀ y, Summable (fun j => ‖f n y j‖))
    (hcover : ∀ δ : ℝ, 0 < δ → ∃ S : Finset I, ∀ W : Finset I, ∀ hSW : S ⊆ W,
      ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop, ∃ e : ↥W ↪ J n,
        (∀ y i, ‖f n y (e i) - g y i.val‖ < τ) ∧
        ∀ y, (∑' j : ((torusFirstTreesImageInChart S W hSW e)ᶜ : Set (J n)), ‖f n y j.val‖) ≤ δ) :
    (∀ y, Summable (fun i => ‖g y i‖)) ∧
      TendstoUniformly (fun n y => ∑' j, f n y j) (fun y => ∑' i, g y i) atTop := by
  have hplan (δ : ℝ) (hδ : 0 < δ) :
      ∃ S : Finset I,
        (∀ y, Summable (fun i : (Sᶜ : Set I) => ‖g y i.val‖) ∧
          (∑' i : (Sᶜ : Set I), ‖g y i.val‖) ≤ δ) ∧
        ∀ W : Finset I, ∀ hSW : S ⊆ W,
          ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop, ∃ e : ↥W ↪ J n,
            (∀ y i, ‖f n y (e i) - g y i.val‖ < τ) ∧
            ∀ y, (∑' j : ((torusFirstTreesImageInChart S W hSW e)ᶜ : Set (J n)), ‖f n y j.val‖) ≤ δ := by
    obtain ⟨S,hS⟩ := hcover δ hδ
    refine ⟨S,?_,hS⟩
    intro y
    have hfin (B : Finset (Sᶜ : Set I)) : (∑ i ∈ B, ‖g y i.val‖) ≤ δ := by
      apply le_of_forall_pos_le_add
      intro ε hε
      let A := B.map ⟨Subtype.val,Subtype.val_injective⟩
      let W := S ∪ A
      have hSW : S ⊆ W := Finset.subset_union_left
      have hAW : A ⊆ W := Finset.subset_union_right
      let τ := ε/(A.card+1 : ℝ)
      have hτ : 0 < τ := by dsimp [τ]; positivity
      obtain ⟨n,hn⟩ := ((hS W hSW τ hτ).and hsum).exists
      obtain ⟨⟨e,he,hTail⟩,habs⟩ := hn
      let CS := torusFirstTreesImageInChart S W hSW e
      let CA := torusFirstTreesImageInChart A W hAW e
      have hdisj : Disjoint S A := by
        rw [Finset.disjoint_left]
        intro i hi hj
        obtain ⟨z,_,hz⟩ := Finset.mem_map.mp hj
        change z.val = i at hz
        exact z.property (hz ▸ hi)
      have hCA : Disjoint CS CA := imageInChart_disjoint S A W hSW hAW e hdisj
      have hsub : (CA : Set (J n)) ⊆ (CSᶜ : Set (J n)) := by
        intro j hj hj'
        exact Finset.disjoint_left.mp hCA hj' hj
      have hab : (∑ j ∈ CA, ‖f n y j‖) ≤ δ := by
        let emb : ↥CA ↪ (CSᶜ : Set (J n)) :=
          ⟨fun j => ⟨j.val,hsub j.property⟩,fun _ _ h =>
            Subtype.ext (congrArg (fun x : (CSᶜ : Set (J n)) => x.val) h)⟩
        let V := CA.attach.map emb
        have hV : (∑ j ∈ V, ‖f n y j.val‖) ≤
            ∑' j : (CSᶜ : Set (J n)), ‖f n y j.val‖ :=
          ((habs y).subtype (p := fun j => j ∈ (CSᶜ : Set (J n)))).sum_le_tsum
            V (fun _ _ => norm_nonneg _)
        have hV' : (∑ j ∈ CA, ‖f n y j‖) ≤
            ∑' j : (CSᶜ : Set (J n)), ‖f n y j.val‖ := by
          dsimp only [V] at hV
          rw [Finset.sum_map] at hV
          change (∑ j ∈ CA.attach, ‖f n y j.val‖) ≤ _ at hV
          rwa [Finset.sum_attach CA (fun j => ‖f n y j‖)] at hV
        exact hV'.trans (hTail y)
      rw [sum_imageInChart] at hab
      have hA : (∑ i ∈ A.attach, ‖g y i.val‖) ≤
          (∑ i ∈ A.attach, ‖f n y (e ⟨i.val,hAW i.property⟩)‖) + (A.card : ℝ)*τ := by
        calc
          _ ≤ ∑ i ∈ A.attach, (‖f n y (e ⟨i.val,hAW i.property⟩)‖ + τ) := by
            apply Finset.sum_le_sum
            intro i _
            exact (norm_le_insert' (g y i.val) (f n y (e ⟨i.val,hAW i.property⟩))).trans
              (add_le_add le_rfl
                (by simpa only [norm_sub_rev] using (he y ⟨i.val,hAW i.property⟩).le))
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_attach]
      rw [Finset.sum_attach A (fun i => ‖g y i‖)] at hA
      have hmap : (∑ i ∈ A, ‖g y i‖) = ∑ i ∈ B, ‖g y i.val‖ := by
        dsimp only [A]
        rw [Finset.sum_map]
        rfl
      rw [← hmap]
      refine hA.trans (add_le_add hab ?_)
      dsimp [τ]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < A.card+1)]
      nlinarith only [hε]
    have hs := summable_of_sum_le (fun _ => norm_nonneg _) hfin
    exact ⟨hs,hs.tsum_le_of_sum_le hfin⟩
  obtain ⟨S,hS,_⟩ := hplan 1 one_pos
  have hsumg (y : Y) : Summable (fun i => ‖g y i‖) := by
    have hs : Summable (fun i : ↥S => ‖g y i.val‖) := Summable.of_finite
    exact (summable_subtype_and_compl (s := (S : Set I))).mp ⟨hs,(hS y).1⟩
  refine ⟨hsumg,?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let δ := ε/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨S,hS,hSP⟩ := hplan δ hδ
  let τ := δ/(S.card+1 : ℝ)
  have hτ : 0 < τ := by dsimp [τ,δ]; positivity
  filter_upwards [hSP S (fun _ hi => hi) τ hτ, hsum] with n hn hs
  intro y
  obtain ⟨e,he,hTail⟩ := hn
  let CS := torusFirstTreesImageInChart S S (fun _ hi => hi) e
  have hfin : ‖(∑ j ∈ CS, f n y j) - (∑ i ∈ S, g y i)‖ ≤ δ := by
    rw [sum_imageInChart,← Finset.sum_attach S,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => (he y i).le)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_attach]
    dsimp [τ]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0 : ℝ) < S.card+1)]
    nlinarith only [hδ]
  have ht : ‖(∑' j, f n y j) - (∑ j ∈ CS, f n y j)‖ ≤ δ := by
    rw [← (hs y).of_norm.sum_add_tsum_compl (s := CS),add_sub_cancel_left]
    exact (norm_tsum_le_tsum_norm ((hs y).subtype _)).trans (hTail y)
  have hp : ‖(∑ i ∈ S, g y i) - ∑' i, g y i‖ ≤ δ := by
    rw [norm_sub_rev,← (hsumg y).of_norm.sum_add_tsum_compl (s := S),add_sub_cancel_left]
    exact (norm_tsum_le_tsum_norm (hS y).1).trans (hS y).2
  rw [dist_eq_norm,norm_sub_rev]
  have heq : ((∑' j, f n y j) - ∑' i, g y i) =
      ((∑' j, f n y j) - ∑ j ∈ CS, f n y j) +
        ((∑ j ∈ CS, f n y j) - ∑ i ∈ S, g y i) +
        ((∑ i ∈ S, g y i) - ∑' i, g y i) := by abel
  rw [heq]
  have h := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht hfin)) hp)
  exact h.trans_lt (by dsimp [δ]; linarith)

end TiltedIsing.Impl.RG
