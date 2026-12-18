-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCarriedPositions
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
import Mathlib.Tactic

/-! # Complete child position sums for a marked vacuum channel -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private noncomputable def sampledVacuumChildWordsEquiv
    {X Y : Type*} [AddCommGroup Y] {r n : ℕ} (a : GaussianOccurrenceFamily (Fin r) n)
    (pivot : (i : Fin r) → Fin (a.words i).length) :
    ((i : Fin r) → {y : Fin (a.words i).length → X × Y // (y (pivot i)).2 = 0}) ×
      (Fin r → Y) ≃ (Fin n → X × Y) where
  toFun p j := (((p.1 (a.owner j)).val (a.wordSlot j)).1,
    ((p.1 (a.owner j)).val (a.wordSlot j)).2 + p.2 (a.owner j))
  invFun z := (fun i => ⟨fun j =>
    ((z ((a.words i).get j)).1, (z ((a.words i).get j)).2 - (z ((a.words i).get (pivot i))).2),
    sub_self _⟩, fun i => (z ((a.words i).get (pivot i))).2)
  left_inv p := by
    have hSlot (i : Fin r) (j : Fin (a.words i).length) :
        (⟨a.owner ((a.words i).get j), a.wordSlot ((a.words i).get j)⟩ :
          Σ i, Fin (a.words i).length) = ⟨i, j⟩ :=
      a.word_slots_bijective.1 (a.get_wordSlot _)
    let z (v : Σ i, Fin (a.words i).length) : X × Y :=
      (((p.1 v.1).val v.2).1, ((p.1 v.1).val v.2).2 + p.2 v.1)
    have ha (i : Fin r) : (z ⟨a.owner ((a.words i).get (pivot i)),
        a.wordSlot ((a.words i).get (pivot i))⟩).2 = p.2 i := by
      rw [hSlot]
      simp only [z, (p.1 i).property, zero_add]
    refine Prod.ext ?_ (funext ha)
    funext i
    apply Subtype.ext
    funext j
    change ((z ⟨a.owner ((a.words i).get j), a.wordSlot ((a.words i).get j)⟩).1,
      (z ⟨a.owner ((a.words i).get j), a.wordSlot ((a.words i).get j)⟩).2 -
      (z ⟨a.owner ((a.words i).get (pivot i)), a.wordSlot ((a.words i).get (pivot i))⟩).2) =
      (p.1 i).val j
    rw [hSlot, ha]
    exact Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv z := by
    funext j
    dsimp only
    rw [a.get_wordSlot, sub_add_cancel]

set_option backward.isDefEq.respectTransparency false in
/-- At a fixed complete vacuum datum, sum over the full positions and jet
labels of every child. A nonempty set of marked children contributes its
absolute mass, while ordinary children use their zero-anchored relative
mass. No torus cardinality enters this estimate (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumChannel_absoluteMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {κ s Λ : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (htranslate : ∀ l m, g l m = g (l.1, l.2 - m.2) (m.1, 0))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) (hGram : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (hp : ∀ l m t, ‖g (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ)
    (hm : ∀ l m, s ^ 2 * (∑ t, ‖g (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ)
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg × Q[Γ]) → ℂ)
    (hK : ∀ i ∉ pins, ∀ y t, ‖K i (fun j => ((y j).1, (y j).2 + t))‖ = ‖K i y‖) :
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0}
    let child (i : Fin (r + 1)) (y : Y i) (t : Q[Γ]) :=
      finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2) *
        ‖K i (fun j => ((y.val j).1, (y.val j).2 + t))‖
    let mass (i : Fin (r + 1)) :=
      ∑ y : Y i, if i ∈ pins then ∑ t, child i y t else child i y 0
    let term (z : Fin (q + q + 0) → JetLeg × Q[Γ]) :=
      (∏ i, K i (z ∘ (a.words i).get)) *
        renormalizedVertexBBFChannel a
          (jetKernelOneStepCovariance g (fun j => z (Fin.castAdd 0 j))) h.1.val h.2.val
    (s ^ 2) ^ r * (∑ z, ‖term z‖) ≤
      (∏ i, mass i) * (Λ ^ r * (s ^ 2) ^ (pins.card - 1)) := by
  classical
  intro Y child mass term
  let X := Fin (r + 1) → Q[Γ]
  let e : ((i : Fin (r + 1)) → Y i) × X ≃ (Fin (q + q + 0) → JetLeg × Q[Γ]) :=
    sampledVacuumChildWordsEquiv a pivot
  have hSlot (i : Fin (r + 1)) (j : Fin (a.words i).length) :
      (⟨a.owner ((a.words i).get j), a.wordSlot ((a.words i).get j)⟩ :
        Σ i, Fin (a.words i).length) = ⟨i, j⟩ :=
    a.word_slots_bijective.1 (a.get_wordSlot _)
  have he (y : (i : Fin (r + 1)) → Y i) (x : X) (i : Fin (r + 1)) (j : Fin (a.words i).length) :
      e (y, x) ((a.words i).get j) = (((y i).val j).1, ((y i).val j).2 + x i) := by
    let f (u : Σ i, Fin (a.words i).length) :=
      (((y u.1).val u.2).1, ((y u.1).val u.2).2 + x u.1)
    exact congrArg f (hSlot i j)
  have hchild (i : Fin (r + 1)) (y : Y i) (t : Q[Γ]) : 0 ≤ child i y t :=
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  let C (y : (i : Fin (r + 1)) → Y i) (x : X) :=
    ∏ i, K i (e (y, x) ∘ (a.words i).get)
  let u (y : (i : Fin (r + 1)) → Y i) (i : Fin (r + 1)) :=
    if i ∈ pins then ∑ t, child i (y i) t else child i (y i) 0
  let rate := Λ ^ r * (s ^ 2) ^ (pins.card - 1)
  have hsplit (v : Fin (r + 1) → ℝ) :
      (∏ i, v i) = (∏ i ∈ pinsᶜ, v i) * ∏ i ∈ pins, v i := by
    have hd : Disjoint pinsᶜ pins := Finset.disjoint_left.mpr
      (fun _ hi hj => (Finset.mem_compl.mp hi) hj)
    rw [← Finset.prod_union hd]
    congr 1
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_compl, true_iff]
    exact (em (i ∈ pins)).symm
  have hBound (y : (i : Fin (r + 1)) → Y i) :
      (s ^ 2) ^ r * (∑ x : X, ‖term (e (y, x))‖) ≤ (∏ i, u y i) * rate := by
    let α (j : Fin (q + q + 0)) := ((y (a.owner j)).val (a.wordSlot j)).1
    let shift (j : Fin (q + q + 0)) := ((y (a.owner j)).val (a.wordSlot j)).2
    let profile (v : pins) (t : Q[Γ]) := child v.val (y v.val) t
    let ordinary := ∏ i ∈ pinsᶜ, child i (y i) 0
    have hfactor (x : X) :
        ‖C y x‖ * (∏ i, finiteVolumeJetBBFPositionWeight Γ κ s
          (fun j => (e (y, x) ((a.words i).get j)).2)) =
        ∏ i, child i (y i) (x i) := by
      rw [norm_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hf : e (y, x) ∘ (a.words i).get =
          fun j => (((y i).val j).1, ((y i).val j).2 + x i) :=
        funext (he y x i)
      rw [hf]
      simp only [he, finiteVolumeJetBBFPositionWeight_translate, child]
      exact mul_comm _ _
    have hOrdinary (i : Fin (r + 1)) (hi : i ∉ pins) (t : Q[Γ]) :
        child i (y i) t = child i (y i) 0 := by
      simp only [child, hK i hi]
    have hpos (x : X) (j : Fin (q + q + 0)) : (α j, x (a.owner j) + shift j) = e (y, x) j :=
      Prod.ext rfl (add_comm _ _)
    have h := hmsosSampledShell_carriedChannel_anchorMass_le Γ hκ hs hΛ g htranslate
      A B hGram hA hB hp hm a h pins root hroot α shift profile
      (fun i t => hchild i.val _ t) (C y) ordinary
      (Finset.prod_nonneg fun i _ => hchild i _ _) (by
        intro x
        have hw (i : Fin (r + 1)) :
            (fun j => x (a.owner ((a.words i).get j)) + shift ((a.words i).get j)) =
              fun j => (e (y, x) ((a.words i).get j)).2 :=
          funext fun j => congrArg Prod.snd (hpos x ((a.words i).get j))
        dsimp only
        simp_rw [hw]
        rw [hfactor x, hsplit]
        apply le_of_eq
        calc
          _ = ordinary * ∏ i ∈ pins, child i (y i) (x i) := by
            congr 1
            exact Finset.prod_congr rfl (fun i hi => hOrdinary i (Finset.mem_compl.mp hi) _)
          _ = _ := congrArg (ordinary * ·)
            (Finset.prod_coe_sort pins (fun i => child i (y i) (x i))).symm)
    dsimp only at h
    have hout (x : X) :
        finiteVolumeJetBBFPositionWeight Γ κ s
          (fun i : Fin 0 => x (a.owner (Fin.natAdd (q + q) i)) + shift (Fin.natAdd (q + q) i)) = 1 := by
      unfold finiteVolumeJetBBFPositionWeight
      simp [finiteVolumeJetDiameter]
    simp only [hout, one_mul, hpos] at h
    refine h.trans_eq ?_
    congr 1
    rw [hsplit (u y)]
    calc
      _ = ordinary * ∏ i ∈ pins, ∑ t, child i (y i) t :=
        congrArg (ordinary * ·) (Finset.prod_coe_sort pins (fun i => ∑ t, child i (y i) t))
      _ = _ := by
        congr 1
        · exact Finset.prod_congr rfl (fun i hi => (ite_eq_right (Finset.mem_compl.mp hi)).symm)
        · exact Finset.prod_congr rfl (fun i hi => (ite_eq_left hi).symm)
  rw [← e.sum_comp (fun z => ‖term z‖), Fintype.sum_prod_type, Finset.mul_sum]
  refine (Finset.sum_le_sum fun y _ => hBound y).trans_eq ?_
  rw [← Finset.sum_mul]
  exact congrArg (· * rate) (Fintype.prod_sum
    (fun i (v : Y i) => if i ∈ pins then ∑ t, child i v t else child i v 0)).symm

end TiltedIsing.Impl.Transfer
