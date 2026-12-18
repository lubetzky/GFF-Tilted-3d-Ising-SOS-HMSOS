-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainOrbitSign
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainWeights
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainUniqueness
import Mathlib.Tactic

/-! # Physical weights of the labelled chain placements -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private theorem chainChildOrder_at_role {n : ℕ} {length : Fin 4 → ℕ}
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (orb : PhysicalT3LabelledCorrectionOrbit length n)
    (v : PhysicalT3ReferenceChainVertex length) :
    let degree (v : PhysicalT3ReferenceChainVertex length) := v.elim 2 (fun _ => 0) + 2
    let h : physicalT3ChainChildDegree orb.1 (orb.1 v) + 2 = degree v :=
      congrArg degree (orb.1.symm_apply_apply v)
    ∀ j : Fin (physicalT3ChainChildDegree orb.1 (orb.1 v) + 2),
      physicalT3ChainChildOrder black edge orb ⟨orb.1 v, j⟩ =
        (physicalT3ChainGroupedSlots black edge).symm
          (physicalT3ChainOwnerSlots length
            ⟨v, physicalT3ChainRolePerm orb v (Fin.cast h j)⟩) := by
  intro degree h j
  have cast_slot (w w' : PhysicalT3ReferenceChainVertex length) (hw : w = w')
      (k : Fin (degree w)) :
      (⟨w, physicalT3ChainRolePerm orb w k⟩ : Σ v, Fin (degree v)) =
        ⟨w', physicalT3ChainRolePerm orb w' (Fin.cast (congrArg degree hw) k)⟩ := by
    subst w'
    rfl
  have hs := (physicalT3_chainChildSlots_apply orb (orb.1 v) j).trans
    (congrArg (physicalT3ChainOwnerSlots length) (cast_slot _ _ (orb.1.symm_apply_apply v) j))
  exact congrArg (physicalT3ChainGroupedSlots black edge).symm hs

/-- The selected internal pairs, labelled placement and receiving test
give the exact original physical coefficient of a native correction
address. Each within-child sign cancels against the corresponding
physical kernel antisymmetry. -/
theorem physicalT3_chainFibre_weight_of_groupedLabels
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    {n : ℕ} (length : Fin 4 → ℕ) (horder : (∑ l, length l) = n)
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (orb : PhysicalT3LabelledCorrectionOrbit length n)
    (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (hlen : ∀ i, (a.words i).length = physicalT3ChainChildDegree orb.1 i+2)
    (F : PhysicalT3PlaneShellCutoff) (full : Fin (n+n+4) → JetLeg × Pt)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (e : Equiv.Perm (Fin (n+n+4))) (σ τ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin 4))
    (hB : ∀ i, e (Fin.castAdd 4 (Fin.castAdd n i)) = Fin.castAdd 4 (Fin.castAdd n (σ i)))
    (hW : ∀ i, e (Fin.castAdd 4 (Fin.natAdd n i)) = Fin.castAdd 4 (Fin.natAdd n (τ i)))
    (hE : ∀ i, e (Fin.natAdd (n+n) i) = Fin.natAdd (n+n) (π i))
    (hword : ∀ i j, e ((a.words i).get j) =
      physicalT3ChainChildOrder black edge orb ⟨i, Fin.cast (hlen i) j⟩)
    (v : PhysicalT3ProductionVertex a [] (F.internal n))
    (hπ : v.2.1 = π)
    (hz : v.2.2.1.val = (fun i : Fin (n+n) => full (e (Fin.castAdd 4 i))))
    (hpairs : List.map σ (contractionHistoryBlack v.2.2.2.2.val) =
      List.map τ (contractionHistoryWhite v.2.2.2.2.val))
    (mask : (i : Fin (n+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Finset FieldOccurrence → ℂ) (J : JetKernel p) (test u z : ℂ) :
    let ext (i : Fin 4) := full (Fin.natAdd (n+n) i)
    let P := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    let U : SourceWord → Raw := fun _ m b x =>
      (if m = 4 then u * P m b x else 0) + (if m = 2 then z * J.value m b x else 0)
    let val := full ∘ (physicalT3ChainGroupedSlots black edge).symm
    let primitive := val ∘ Sum.inl
    let quad (s : Σ l : Fin 4, Fin (length l)) (j : Fin 2) := val (.inr (s, decide (j = 0)))
    (∀ i, mask i (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i)) →
    test * physicalT3ProductionVertexWeight mask g U (Prod.fst ∘ ext) (Prod.snd ∘ ext) v =
      (u * z^n) * (((n+1).factorial : ℂ)⁻¹ *
        ((Nat.factorial 4 : ℂ) * (Nat.factorial 2 : ℂ)^n)⁻¹ *
        ((-1 : ℂ)^n * (∏ s : Σ l : Fin 4, Fin (length l),
          g (val (physicalT3ChainContractedSlot length black s true))
            (val (physicalT3ChainContractedSlot length black s false)))) *
        P 4 (Prod.fst ∘ primitive) (Prod.snd ∘ primitive) *
        (∏ s, J.value 2 (Prod.fst ∘ quad s) (Prod.snd ∘ quad s)) * test) := by
  intro ext P U val primitive quad hm
  have howner j : a.owner j =
      orb.1 (physicalT3ChainSlotOwner (physicalT3ChainGroupedSlots black edge (e j))) := by
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp ((firstTreeOccurrence_mem_word_iff a j (a.owner j)).mpr rfl)
    let i := a.owner j
    rw [← hk, hword]
    have ho := physicalT3_chainChildOrder_owner black edge orb
      (physicalT3ChainChildOrder black edge orb ⟨i, Fin.cast (hlen i) k⟩)
    rw [Equiv.symm_apply_apply] at ho
    exact (a.support i _ (List.get_mem _ _)).trans ho
  have hdeg i : (a.words i).length = if i = orb.1 none then 4 else 2 := by
    rw [hlen]
    by_cases hi : i = orb.1 none
    · subst i
      simp [physicalT3ChainChildDegree]
    · rw [if_neg hi]
      have he : orb.1.symm i ≠ none := fun he => hi (orb.1.symm_apply_eq.mp he)
      cases h : orb.1.symm i with
      | none => exact (he h).elim
      | some s => simp [physicalT3ChainChildDegree, h]
  have hz' : (fun i => full (e (Fin.castAdd 4 i))) ∈ F.internal n := hz ▸ v.2.2.1.property
  obtain ⟨v',hπ',hz'',_,hpairs',hw,hweight⟩ := physicalT3_chainVertex_of_groupedLabels
    length black edge orb.1 a hdeg F full g e σ τ π hB hW hE howner hz'
  have hv : v = v' := physicalT3_chainProduction_eq_of_groupedSlots v v' σ τ rfl
    (hπ.trans hπ'.symm) (hz.trans hz''.symm) hpairs hpairs'
  subst v'
  have hlen₀ : (a.words (orb.1 none)).length = 4 := by simp [hdeg]
  have hlen₂ s : (a.words (orb.1 (some s))).length = 2 := by simp [hdeg]
  have hw₀ : physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v (orb.1 none) =
      primitive ∘ orb.2.1 ∘ Fin.cast hlen₀ := by
    funext j
    rw [hw, hword]
    have h := chainChildOrder_at_role black edge orb none (Fin.cast (hlen (orb.1 none)) j)
    refine (congrArg full h).trans ?_
    apply congrArg (fun k : Fin 4 => full ((physicalT3ChainGroupedSlots black edge).symm
      (.inl (orb.2.1 k))))
    exact Fin.ext rfl
  have hw₂ s : physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v (orb.1 (some s)) =
      quad s ∘ orb.2.2 s ∘ Fin.cast (hlen₂ s) := by
    funext j
    rw [hw, hword]
    have h := chainChildOrder_at_role black edge orb (some s) (Fin.cast (hlen (orb.1 (some s))) j)
    refine (congrArg full h).trans ?_
    apply congrArg (fun k : Fin 2 => full ((physicalT3ChainGroupedSlots black edge).symm
      (.inr (s, decide (orb.2.2 s k = 0)))))
    exact Fin.ext rfl
  have hsign := physicalT3_chainNativeConcat_sign_of_childOrder length black edge orb a e hlen hword
  rw [horder] at hsign
  let line (s : Σ l : Fin 4, Fin (length l)) :=
    g (val (physicalT3ChainContractedSlot length black s true))
      (val (physicalT3ChainContractedSlot length black s false))
  have hline : (∏ i : Fin n, g (full (Fin.castAdd 4 (Fin.castAdd n i)))
        (full (Fin.castAdd 4 (Fin.natAdd n i)))) = ∏ s, line s := by
    rw [← Equiv.prod_comp edge]
    apply Finset.prod_congr rfl
    intro s _
    dsimp only [line]
    rw [show val (physicalT3ChainContractedSlot length black s true) =
        full (Fin.castAdd 4 (Fin.castAdd n (edge s))) from by
          rw [← physicalT3_chainGroupedSlots_contracted black edge s true]
          simp [val],
      show val (physicalT3ChainContractedSlot length black s false) =
        full (Fin.castAdd 4 (Fin.natAdd n (edge s))) from by
          rw [← physicalT3_chainGroupedSlots_contracted black edge s false]
          simp [val]]
  rw [hsign, hline] at hweight
  have hf : physicalT3PlaneVertexFactor g v =
      ((n+1).factorial : ℂ)⁻¹ * ((Nat.factorial 4 : ℂ) * (Nat.factorial 2 : ℂ)^n)⁻¹ *
      ((-1 : ℂ)^n * ∏ s, line s) * ((orb.2.1.sign : ℂ) * ∏ s, ((orb.2.2 s).sign : ℂ)) := by
    rw [hweight]
    ring
  exact physicalT3_chainWeight_of_wordOrder_and_vertexFactor v orb mask g ext K J
    primitive quad hlen₀ hlen₂ hw₀ hw₂ hm (∏ s, line s) test u z hf

end TiltedIsing.Impl.RG.Packet3
