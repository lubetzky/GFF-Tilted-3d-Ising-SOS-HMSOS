-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ImageWeight
public import TiltedIsing.Impl.Interface.TranslateCount

/-! # Vertical translations of actual bubble-free interfaces
the proof of Proposition 6.19 [`prop:physical-interface-law`]. The slab in the unbounded carrier
is existential; changing it neither adds configurations nor counts them twice.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
noncomputable section

private theorem verticalRayPath (σ : Cube → Bool) (c : Cube) (d : ℤ)
    (hd : d = -1 ∨ d = 1) (m : ℕ)
    (hs : ∀ j : ℕ, j ≤ m → σ (c + (0,0,(j : ℤ)*d)) = σ c) :
    Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ c)
      c (c + (0,0,(m : ℤ)*d)) := by
  induction m with
  | zero => simpa [Prod.add_def] using (Relation.ReflTransGen.refl
      (r := fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ c) (a := c))
  | succ m ih =>
    apply Relation.ReflTransGen.tail (ih (fun j hj => hs j (by omega)))
    refine ⟨?_, hs (m+1) le_rfl⟩
    rcases hd with rfl | rfl <;>
      constructor
    · intro h
      have := congrArg (fun x : Cube => x.2.2) h
      simp at this
    · simp [TiltedIsing.StarAdj, Prod.add_def]
    · intro h
      have := congrArg (fun x : Cube => x.2.2) h
      simp at this
    · simp [TiltedIsing.StarAdj, Prod.add_def]

/-- The no-bubble condition is independent of the chosen slab witness, provided
the spin satisfies both slab cutoffs (the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
theorem physicalInterface_bubbleFree_changeCutoff (n Θ₁ Θ₂ : ℕ+) (N M : ℕ)
    (σ : Cube → Bool) (hN : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N)
    (hM : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hNB : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ N σ) :
    TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ := by
  intro c
  obtain ⟨b, hp, hb⟩ := hNB c
  cases hc : σ c with
  | true =>
    have hbN : interfaceTiltedHeight n Θ₁ Θ₂ b < -(N : ℝ) := by
      exact (inBottomSlab_iff_interfaceTiltedHeight _ _ _ _ _).mp (by simpa [hc] using hb)
    obtain ⟨m, hm⟩ := exists_nat_gt (interfaceTiltedHeight n Θ₁ Θ₂ b + (M : ℝ))
    have hspin (j : ℕ) : σ (b+(0,0,-(j : ℤ))) = true := by
      apply hN.2.1
      apply (inBottomSlab_iff_interfaceTiltedHeight _ _ _ _ _).mpr
      rw [interfaceTiltedHeight_vertical]
      push_cast
      linarith
    have hpath := verticalRayPath σ b (-1) (Or.inl rfl) m (by
      intro j _
      simpa using (hspin j).trans (by simpa [Prod.add_def] using (hspin 0).symm))
    refine ⟨b+(0,0,-(m : ℤ)), ?_, ?_⟩
    · have hbspin : σ b = σ c := by simpa [Prod.add_def, hc] using hspin 0
      have hpath' := hp.trans (by simpa [hbspin] using hpath)
      simpa [hc] using hpath'
    · simp only [hc, if_true]
      apply (inBottomSlab_iff_interfaceTiltedHeight _ _ _ _ _).mpr
      rw [interfaceTiltedHeight_vertical]
      push_cast
      linarith
  | false =>
    have hbN : (N : ℝ) < interfaceTiltedHeight n Θ₁ Θ₂ b := by
      exact (inTopSlab_iff_interfaceTiltedHeight _ _ _ _ _).mp (by simpa [hc] using hb)
    obtain ⟨m, hm⟩ := exists_nat_gt ((M : ℝ) - interfaceTiltedHeight n Θ₁ Θ₂ b)
    have hspin (j : ℕ) : σ (b+(0,0,(j : ℤ))) = false := by
      apply hN.2.2
      apply (inTopSlab_iff_interfaceTiltedHeight _ _ _ _ _).mpr
      rw [interfaceTiltedHeight_vertical]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hpath := verticalRayPath σ b 1 (Or.inr rfl) m (by
      intro j _
      simpa using (hspin j).trans (by simpa [Prod.add_def] using (hspin 0).symm))
    refine ⟨b+(0,0,(m : ℤ)), ?_, ?_⟩
    · have hbspin : σ b = σ c := by simpa [Prod.add_def, hc] using hspin 0
      have hpath' := hp.trans (by simpa [hbspin] using hpath)
      simpa [hc] using hpath'
    · simp only [hc, Bool.false_eq_true, if_false]
      apply (inTopSlab_iff_interfaceTiltedHeight _ _ _ _ _).mpr
      rw [interfaceTiltedHeight_vertical]
      push_cast
      linarith

/-- Translating vertically preserves all physical period identities and gives
a slab witness enlarged by the absolute translation (the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
theorem physicalInterface_vertical_mem (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N) (k : ℤ) :
    interfaceVerticalTranslate σ k ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ (N+k.natAbs) := by
  apply (interfaceFitsBand_iff_translate_mem n Θ₁ Θ₂ N _ σ hσ k).mp
  have hk : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs k]
    rfl
  have hk₁ := neg_abs_le (k : ℝ)
  have hk₂ := le_abs_self (k : ℝ)
  rw [hk] at hk₁ hk₂
  constructor
  · intro c hc
    have hu : interfaceTiltedHeight n Θ₁ Θ₂ c ≤ N := by
      by_contra h
      have hf := hσ.2.2 c ((inTopSlab_iff_interfaceTiltedHeight _ _ _ _ _).mpr
        (lt_of_not_ge h))
      simp [hc] at hf
    push_cast
    linarith
  · intro c hc
    have hl : -(N : ℝ) ≤ interfaceTiltedHeight n Θ₁ Θ₂ c := by
      by_contra h
      have ht := hσ.2.1 c ((inBottomSlab_iff_interfaceTiltedHeight _ _ _ _ _).mpr
        (lt_of_not_ge h))
      simp [hc] at ht
    push_cast
    linarith

/-- A common vertical translation preserves the source no-bubble paths.
The target slab may be any slab containing the translated configuration. -/
theorem physicalInterface_vertical_bubbleFree (n Θ₁ Θ₂ : ℕ+) (N M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N)
    (hNB : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ N σ) (k : ℤ)
    (ht : interfaceVerticalTranslate σ k ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M (interfaceVerticalTranslate σ k) := by
  let L := N + M + k.natAbs
  have hL : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ L := by
    have hfit : InterfaceFitsBand n Θ₁ Θ₂ σ L 0 := by
      constructor
      · intro c hc
        have h := (physicalInterface_vertical_mem n Θ₁ Θ₂ N σ hσ 0).2.2
        by_contra hh
        have hs := h c (by
          apply (inTopSlab_iff_interfaceTiltedHeight _ _ _ _ _).mpr
          dsimp [L] at hh
          push_cast at hh
          simp only [Nat.zero_add, Int.natAbs_zero, Nat.add_zero]
          linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) k.natAbs])
        simpa [interfaceVerticalTranslate, Prod.add_def, hc] using hs
      · intro c hc
        by_contra hh
        have hs := hσ.2.1 c (by
          apply (inBottomSlab_iff_interfaceTiltedHeight _ _ _ _ _).mpr
          dsimp [L] at hh
          push_cast at hh
          linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) k.natAbs])
        simp [hc] at hs
    have hz : interfaceVerticalTranslate σ 0 = σ := by
      funext c
      change σ (c+(0,0,-(0 : ℤ))) = σ c
      congr 1
      ext <;> simp
    rw [← hz]
    exact (interfaceFitsBand_iff_translate_mem n Θ₁ Θ₂ N L σ hσ 0).mp hfit
  have hNB' := physicalInterface_bubbleFree_changeCutoff n Θ₁ Θ₂ N L σ hσ hL hNB
  have hk : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs k]
    rfl
  have hk₁ := neg_abs_le (k : ℝ)
  have hk₂ := le_abs_self (k : ℝ)
  rw [hk] at hk₁ hk₂
  intro c
  obtain ⟨b, hp, hb⟩ := hNB' (c+(0,0,-k))
  refine ⟨b+(0,0,k), ?_, ?_⟩
  · have hmap := hp.lift
      (p := fun a b => TiltedIsing.StarAdj a b ∧
        interfaceVerticalTranslate σ k b = interfaceVerticalTranslate σ k c)
      (fun a : Cube => a+(0,0,k)) (by
      intro a b hab
      change TiltedIsing.StarAdj (a+(0,0,k)) (b+(0,0,k)) ∧
        interfaceVerticalTranslate σ k (b+(0,0,k)) = interfaceVerticalTranslate σ k c
      refine ⟨?_, ?_⟩
      · rcases hab.1 with ⟨hne, hdist⟩
        constructor
        · exact fun h => hne (add_right_cancel h)
        · simpa [Prod.add_def] using hdist
      · simpa [interfaceVerticalTranslate, Prod.add_def] using hab.2)
    simpa [Function.onFun, Prod.add_def] using hmap
  · cases hc : σ (c+(0,0,-k)) with
    | true =>
      have hb' := (inBottomSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ L b).mp
        (by simpa [hc] using hb)
      simp only [interfaceVerticalTranslate, hc, if_true]
      apply (inBottomSlab_iff_interfaceTiltedHeight _ _ _ _ _).mpr
      rw [interfaceTiltedHeight_vertical]
      dsimp [L] at hb'
      push_cast at hb'
      linarith [Nat.cast_nonneg (α := ℝ) N]
    | false =>
      have hb' := (inTopSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ L b).mp
        (by simpa [hc] using hb)
      simp only [interfaceVerticalTranslate, hc, Bool.false_eq_true, if_false]
      apply (inTopSlab_iff_interfaceTiltedHeight _ _ _ _ _).mpr
      rw [interfaceTiltedHeight_vertical]
      dsimp [L] at hb'
      push_cast at hb'
      linarith [Nat.cast_nonneg (α := ℝ) N]

/-- The actual vertical action on unbounded bubble-free interfaces, the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceVerticalAction {n Θ₁ Θ₂ : ℕ+} (k : ℤ)
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : UnboundedBubbleFreeInterface n Θ₁ Θ₂ := by
  let N := I.2.choose
  have hN := I.2.choose_spec.1
  have hNB := I.2.choose_spec.2
  have ht := physicalInterface_vertical_mem n Θ₁ Θ₂ N I.1 hN k
  exact ⟨interfaceVerticalTranslate I.1 k, N+k.natAbs, ht,
    physicalInterface_vertical_bubbleFree n Θ₁ Θ₂ N _ I.1 hN hNB k ht⟩

@[simp] theorem physicalInterfaceVerticalAction_val {n Θ₁ Θ₂ : ℕ+} (k : ℤ)
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    (physicalInterfaceVerticalAction k I).1 = interfaceVerticalTranslate I.1 k := by
  rfl

theorem physicalInterfaceVerticalAction_comp {n Θ₁ Θ₂ : ℕ+} (k l : ℤ)
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    physicalInterfaceVerticalAction k (physicalInterfaceVerticalAction l I) =
      physicalInterfaceVerticalAction (k+l) I := by
  apply Subtype.ext
  simp only [physicalInterfaceVerticalAction_val]
  funext c
  simp [interfaceVerticalTranslate, Prod.add_def, add_assoc, add_comm, add_left_comm]

@[simp] theorem physicalInterfaceVerticalAction_zero {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : physicalInterfaceVerticalAction 0 I = I := by
  apply Subtype.ext
  funext c
  simp [interfaceVerticalTranslate, Prod.add_def]

/-- The physical root is the charge of the third-stage column, which is
the SOS height `(T₃ I)(0)` (Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
def physicalInterfaceRootHeight {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : ℤ := TiltedIsing.columnHeight I.1 (0,0)

/-- Column charge equals the height of the actual third-stage sorted surface,
so this root is exactly the source's `(T₃ I)(0)` (Proposition 6.19 [`prop:physical-interface-law`]). -/
theorem physicalInterfaceRootHeight_eq_thirdStage {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    physicalInterfaceRootHeight I = TiltedIsing.columnHeight (tetris 2 I.1) (0,0) := by
  obtain ⟨N,hN,_⟩ := I.2
  unfold physicalInterfaceRootHeight
  rw [← charge_column_eq_columnHeight, ← charge_column_eq_columnHeight]
  exact (tetris_preserves_charge 2 I.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ N I.1 hN 2) (0,0,0)).symm

theorem physicalInterfaceRootHeight_action {n Θ₁ Θ₂ : ℕ+} (k : ℤ)
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    physicalInterfaceRootHeight (physicalInterfaceVerticalAction k I) =
      physicalInterfaceRootHeight I + k := by
  obtain ⟨N,hN,_⟩ := I.2
  have he := charge_shift (fiber 2 I.1 (0,0,0))
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ N I.1 hN 2 _) k
  unfold physicalInterfaceRootHeight
  rw [physicalInterfaceVerticalAction_val, ← charge_column_eq_columnHeight,
    ← charge_column_eq_columnHeight]
  change charge (fun z => I.1 (0,0,z-k)) = charge (fiber 2 I.1 (0,0,0)) + k
  exact he

/-- Vertical translation bijects the actual disagreement bonds in one physical
period cell, so the frozen area is invariant (the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
theorem physicalInterface_area_vertical (n : ℕ+) (σ : Cube → Bool) (k : ℤ) :
    TiltedIsing.isingEnergy n (interfaceVerticalTranslate σ k) =
      TiltedIsing.isingEnergy n σ := by
  let f : Cube × Fin 3 → Cube × Fin 3 := fun b => (b.1+(0,0,k), b.2)
  have hmem (b : Cube × Fin 3) :
      f b ∈ interfaceCellBonds n (interfaceVerticalTranslate σ k) ↔
        b ∈ interfaceCellBonds n σ := by
    have hspin (c : Cube) : interfaceVerticalTranslate σ k (c+(0,0,k)) = σ c := by
      change σ ((c+(0,0,k))+(0,0,-k)) = σ c
      congr 1
      ext <;> simp [Prod.add_def]
    have hcomm : b.1+(0,0,k)+TiltedIsing.unitVec b.2 =
        (b.1+TiltedIsing.unitVec b.2)+(0,0,k) := by abel
    change (0 ≤ (b.1+(0,0,k)).1 ∧ (b.1+(0,0,k)).1 < _ ∧
      0 ≤ (b.1+(0,0,k)).2.1 ∧ (b.1+(0,0,k)).2.1 < _ ∧
      interfaceVerticalTranslate σ k (b.1+(0,0,k)) ≠
        interfaceVerticalTranslate σ k (b.1+(0,0,k)+TiltedIsing.unitVec b.2)) ↔ _
    rw [hcomm, hspin, hspin]
    simp [interfaceCellBonds, Prod.add_def]
  have himage : f '' interfaceCellBonds n σ =
      interfaceCellBonds n (interfaceVerticalTranslate σ k) := by
    ext b
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (hmem a).mpr ha
    · intro hb
      let a : Cube × Fin 3 := (b.1+(0,0,-k), b.2)
      have ha : f a = b := by
        ext <;> simp [a,f,Prod.add_def]
      exact ⟨a, (hmem a).mp (ha.symm ▸ hb), ha⟩
  have hinj : Function.Injective f := by
    intro a b h
    apply Prod.ext
    · exact add_right_cancel (congrArg Prod.fst h)
    · simpa only [f] using congrArg Prod.snd h
  change (interfaceCellBonds n (interfaceVerticalTranslate σ k)).ncard =
    (interfaceCellBonds n σ).ncard
  rw [← himage]
  exact Set.ncard_image_of_injective _ hinj

end
end TiltedIsing.Impl.Transfer
