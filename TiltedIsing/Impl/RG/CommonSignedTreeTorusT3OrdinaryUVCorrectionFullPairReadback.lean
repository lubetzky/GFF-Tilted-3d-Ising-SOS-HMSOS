-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionFullSign
import Mathlib.Tactic

/-! # Physical full-tree weights with the selected pairs retained -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

/-- At a fixed cut, the prescribed full set of contracted pairs can be
inserted into the native tree address in its required edge order. The
signed vertex factor has the original path product and the labelled
child-word sign. The history records which original black and white
labels were paired, including when distinct labels share one owner. -/
theorem physicalT3_fullCorrectionVertex_with_pairs_of_edges
    {n : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    (F : PhysicalT3PlaneShellCutoff) (full : Fin (n+n+4) → JetLeg × Pt)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (e : Equiv.Perm (Fin (n+n+4))) (σ τ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin 4))
    (hB : ∀ i, e (Fin.castAdd 4 (Fin.castAdd n i)) = Fin.castAdd 4 (Fin.castAdd n (σ i)))
    (hW : ∀ i, e (Fin.castAdd 4 (Fin.natAdd n i)) = Fin.castAdd 4 (Fin.natAdd n (τ i)))
    (hE : ∀ i, e (Fin.natAdd (n+n) i) = Fin.natAdd (n+n) (π i))
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (hs : S.toList.length = n) (ρ : Equiv.Perm (Fin n))
    (hedge : ∀ i : Fin S.toList.length,
      s(a.blackVertex (σ.symm (ρ (Fin.cast hs i))), a.whiteVertex (τ.symm (ρ (Fin.cast hs i)))) =
        s((S.toList.get i).1.1, (S.toList.get i).1.2)) :
    let z (i : Fin (n+n)) := full (e (Fin.castAdd 4 i))
    let ext (i : Fin 4) := full (Fin.natAdd (n+n) i)
    z ∈ F.internal n →
    ∃ v : PhysicalT3ProductionVertex a [] (F.internal n),
      v.2.1 = π ∧ v.2.2.1.val = z ∧ v.2.2.2.1.val = S ∧
      List.map σ (contractionHistoryBlack v.2.2.2.2.val) =
        List.map τ (contractionHistoryWhite v.2.2.2.2.val) ∧
      (∀ i j, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i j =
        full (e ((a.words i).get j))) ∧
      (physicalT3PlaneVertexFactor g v =
        ((n+1).factorial : ℂ)⁻¹ * ((Nat.factorial 4 : ℂ) * (Nat.factorial 2 : ℂ)^n)⁻¹ *
          ((((e * gaussianOccurrencePermutation _ a.partition).sign : ℂ)) * pairNormalization n) *
          ∏ i : Fin n, g (full (Fin.castAdd 4 (Fin.castAdd n i)))
            (full (Fin.castAdd 4 (Fin.natAdd n i)))) := by
  intro z ext hz
  obtain ⟨hist, hcompat, hb, hw, hsign, hprod⟩ :=
    physicalT3_fullCorrectionHistory_of_edges S.toList hs a.blackVertex a.whiteVertex
      (jetKernelOneStepCovariance g z) σ.symm τ.symm ρ hedge
  let v : PhysicalT3ProductionVertex a [] (F.internal n) :=
    ⟨Fin.elim0, π, ⟨z,hz⟩, ⟨⟨S,hS⟩,
      ⟨hist, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcompat⟩⟩⟩⟩
  have hocc : physicalT3PlaneOccurrences (Prod.fst ∘ ext) (Prod.snd ∘ ext) v = full ∘ e := by
    funext j
    refine Fin.addCases (m := n+n) (n := 4) ?_ ?_ j
    · intro i
      change Fin.append z (ext ∘ π) (Fin.castAdd 4 i) = _
      exact Fin.append_left z (ext ∘ π) i
    · intro i
      change Fin.append z (ext ∘ π) (Fin.natAdd (n+n) i) = _
      refine (Fin.append_right z (ext ∘ π) i).trans ?_
      exact congrArg full (hE i).symm
  refine ⟨v, rfl, rfl, rfl, ?_, fun i j => congrFun hocc ((a.words i).get j), ?_⟩
  · change List.map σ (contractionHistoryBlack hist) =
      List.map τ (contractionHistoryWhite hist)
    simp only [hb, hw, List.map_ofFn, Function.comp_def, Equiv.Perm.mul_apply,
      Equiv.apply_symm_apply]
  have hsign' : contractionHistorySign hist = σ.sign * τ.sign := by
    simpa using hsign
  have hF := physicalT3_fullCorrection_sign_of_labels a e σ τ π hB hW hE hist hsign'
  rw [physicalT3_taggedQuartic_vertexFactor_of_childDegrees v tag hlen]
  change _ * _ * ((π.sign : ℂ) * a.wickSign * (contractionHistorySign hist : ℂ)) *
      contractionCovarianceProduct (jetKernelOneStepCovariance g z) hist = _
  rw [hF, hprod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change g (full (e (Fin.castAdd 4 (Fin.castAdd n (σ.symm i)))))
      (full (e (Fin.castAdd 4 (Fin.natAdd n (τ.symm i))))) = _
  rw [hB, hW, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end TiltedIsing.Impl.RG.Packet3
