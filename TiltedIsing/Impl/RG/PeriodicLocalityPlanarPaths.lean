-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarExtension

/-! # Local end-reaching paths in a periodic extension

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Only the finite support and its collar are used:
end-reaching paths stop on first exit at an unchanged graph column.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem phaseTail_transfer (σ τ : Cube → Bool) (b : Bool) (x : Cube)
    (heq : ∀ z, σ (x.1, x.2.1, z) = τ (x.1, x.2.1, z)) :
    footprintPhaseTail σ b x → footprintPhaseTail τ b x := by
  cases b <;> simp only [footprintPhaseTail, Bool.false_eq_true, ite_false, ite_true]
  · rintro ⟨v, R, hx, hy, hz, htail⟩
    refine ⟨v, R, hx, hy, hz, ?_⟩
    intro z hz
    have he := heq z
    rw [hx, hy] at he
    exact he.symm.trans (htail z hz)
  · rintro ⟨v, L, hx, hy, hz, htail⟩
    refine ⟨v, L, hx, hy, hz, ?_⟩
    intro z hz
    have he := heq z
    rw [hx, hy] at he
    exact he.symm.trans (htail z hz)

private theorem phaseTail_graph (σ : Cube → Bool) (h : Square → ℤ) (D : Set Square)
    (hout : ∀ c, squareOfCube c ∉ D → σ c = sosSpin h c)
    (b : Bool) (x : Cube) (hx : squareOfCube x ∉ D) (hspin : σ x = b) :
    footprintPhaseTail σ b x := by
  have hbase : sosSpin h x = b := (hout x hx).symm.trans hspin
  have htail : footprintPhaseTail (sosSpin h) b x := by
    cases b
    · exact sosSpin_vacantTail h hbase
    · exact sosSpin_occupiedTail h hbase
  apply phaseTail_transfer (sosSpin h) σ b x _ htail
  intro z
  exact (hout (x.1, x.2.1, z) hx).symm

private theorem phasePath_split {σ : Cube → Bool} {b : Bool} {D : Set Square}
    {x y : Cube} (hx : squareOfCube x ∈ D) (p : footprintPhasePath σ b x y) :
    (Relation.ReflTransGen (fun u v => squareOfCube u ∈ D ∧ squareOfCube v ∈ D ∧
      σ u = b ∧ σ v = b ∧ TiltedIsing.StarAdj u v) x y ∧ squareOfCube y ∈ D) ∨
    ∃ q z, Relation.ReflTransGen (fun u v => squareOfCube u ∈ D ∧ squareOfCube v ∈ D ∧
      σ u = b ∧ σ v = b ∧ TiltedIsing.StarAdj u v) x q ∧
      squareOfCube q ∈ D ∧ σ q = b ∧ σ z = b ∧ TiltedIsing.StarAdj q z ∧
        squareOfCube z ∉ D := by
  induction p with
  | refl => exact Or.inl ⟨.refl, hx⟩
  | @tail y z p hyz ih =>
    rcases ih with ⟨pD, hy⟩ | ⟨q, w, pD, hq, hqb, hwb, hqw, hw⟩
    · by_cases hz : squareOfCube z ∈ D
      · exact Or.inl ⟨pD.tail ⟨hy, hz, hyz⟩, hz⟩
      · exact Or.inr ⟨y, z, pD, hy, hyz.1, hyz.2.1, hyz.2.2, hz⟩
    · exact Or.inr ⟨q, w, pD, hq, hqb, hwb, hqw, hw⟩

private theorem phasePath_transfer {σ τ : Cube → Bool} {b : Bool} {D : Set Square}
    {x y : Cube}
    (p : Relation.ReflTransGen (fun u v => squareOfCube u ∈ D ∧ squareOfCube v ∈ D ∧
      σ u = b ∧ σ v = b ∧ TiltedIsing.StarAdj u v) x y)
    (heq : ∀ c, squareOfCube c ∈ D → σ c = τ c) : footprintPhasePath τ b x y := by
  induction p with
  | refl => exact .refl
  | @tail y z p hyz ih =>
    exact ih.tail ⟨(heq y hyz.1).symm.trans hyz.2.2.1,
      (heq z hyz.2.1).symm.trans hyz.2.2.2.1, hyz.2.2.2.2⟩

/-- End-reaching paths from a supported column transfer to any configuration
agreeing on the support collar. The target may have other, separated defects
outside this collar. -/
theorem planarChart_phasePath_transfer (σ τ : Cube → Bool) (h : Square → ℤ)
    (S : Finset Square)
    (hout : ∀ c, squareOfCube c ∉ S → σ c = sosSpin h c)
    (heq : ∀ c, squareOfCube c ∈ nbhd1 (S : Set Square) → σ c = τ c)
    (b : Bool) (x : Cube) (hx : squareOfCube x ∈ S)
    (hpath : ∃ y, footprintPhasePath σ b x y ∧ footprintPhaseTail σ b y) :
    ∃ y, footprintPhasePath τ b x y ∧ footprintPhaseTail τ b y := by
  have heqD : ∀ c, squareOfCube c ∈ (S : Set Square) → σ c = τ c :=
    fun c hc => heq c (support_mem_nbhd1 S hc)
  obtain ⟨y, hp, hy⟩ := hpath
  rcases phasePath_split (D := (S : Set Square)) hx hp with
    ⟨pD, hyD⟩ | ⟨q, z, pD, hqD, hqb, hzb, hqz, hzD⟩
  · refine ⟨y, phasePath_transfer pD heqD, phaseTail_transfer σ τ b y ?_ hy⟩
    intro k
    exact heqD _ hyD
  · have hzN : squareOfCube z ∈ nbhd1 (S : Set Square) := by
      have hproj := starAdj_squareProjection hqz
      have hdist : sqStarDist (squareOfCube z) (squareOfCube q) ≤ 1 := by
        rcases hproj with he | he
        · simp [he, sqStarDist_eq_supDist]
        · have hstar : SqStarAdj (squareOfCube z) (squareOfCube q) :=
            (show sqStarGraph.Adj _ _ from he).symm
          rw [sqStarDist_eq_supDist, hstar.2]
      change sInf ((fun v => (sqStarDist (squareOfCube z) v : WithTop ℕ)) ''
        (S : Set Square)) ≤ 1
      exact (sInf_le (Set.mem_image_of_mem _ hqD)).trans (by exact_mod_cast hdist)
    have htail := phaseTail_graph σ h (S : Set Square) hout b z hzD hzb
    refine ⟨z, (phasePath_transfer pD heqD).tail
      ⟨(heqD q hqD).symm.trans hqb, (heq z hzN).symm.trans hzb, hqz⟩,
      phaseTail_transfer σ τ b z ?_ htail⟩
    intro k
    exact heq _ hzN

/-- Translating a same-phase path by a prescribed physical period preserves
it in a periodic configuration. -/
theorem quotientPeriodic_phasePath_translate (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ) (p : Q.periods)
    (b : Bool) {x y : Cube} (hp : footprintPhasePath σ b x y) :
    footprintPhasePath σ b (quotientTranslateCube Q p x) (quotientTranslateCube Q p y) := by
  induction hp with
  | refl => exact .refl
  | @tail y z hp hyz ih =>
    apply ih.tail
    refine ⟨(hσ p y).trans hyz.1, (hσ p z).trans hyz.2.1, ?_⟩
    simpa [quotientTranslateCube, TiltedIsing.StarAdj, Prod.ext_iff] using hyz.2.2

/-- Vertical tails translate by the height-offset homomorphism. -/
theorem quotientPeriodic_phaseTail_translate (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ) (p : Q.periods)
    (b : Bool) {x : Cube} (ht : footprintPhaseTail σ b x) :
    footprintPhaseTail σ b (quotientTranslateCube Q p x) := by
  cases b <;> simp only [footprintPhaseTail, Bool.false_eq_true, ite_false, ite_true] at ht ⊢
  · obtain ⟨v, R, hx, hy, hz, htail⟩ := ht
    refine ⟨v+p.val, R+Q.heightOffset p, ?_, ?_, ?_, ?_⟩
    · change x.1+p.val.1 = v.1+p.val.1
      omega
    · change x.2.1+p.val.2 = v.2+p.val.2
      omega
    · change R+Q.heightOffset p ≤ x.2.2+Q.heightOffset p
      omega
    · intro z hz
      have hh := hσ p (v.1, v.2, z-Q.heightOffset p)
      simpa [quotientTranslateCube] using hh.trans (htail _ (by omega))
  · obtain ⟨v, L, hx, hy, hz, htail⟩ := ht
    refine ⟨v+p.val, L+Q.heightOffset p, ?_, ?_, ?_, ?_⟩
    · change x.1+p.val.1 = v.1+p.val.1
      omega
    · change x.2.1+p.val.2 = v.2+p.val.2
      omega
    · change x.2.2+Q.heightOffset p < L+Q.heightOffset p
      omega
    · intro z hz
      have hh := hσ p (v.1, v.2, z-Q.heightOffset p)
      simpa [quotientTranslateCube] using hh.trans (htail _ (by omega))

end
end TiltedIsing.Impl.RG

