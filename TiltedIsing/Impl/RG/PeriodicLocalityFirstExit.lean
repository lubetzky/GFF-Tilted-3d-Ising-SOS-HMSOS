-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryActivityTransport
public import TiltedIsing.Impl.Tetris.QuotientActivity

/-! # First exit on full periodic support lifts

See the proof of Lemma 4.10 [`lem:periodic-locality`]: reference replacement must work on the complete lift of a
quotient support, which need not be finite. First exit uses only a finite
path and therefore works on an arbitrary set of columns.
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

theorem periodicPhasePath_firstExit_transport (σ τ : Cube → Bool) (h : Square → ℤ)
    (D : Set Square)
    (heq : ∀ c, squareOfCube c ∈ nbhd1 D → σ c = τ c)
    (hout : ∀ c, squareOfCube c ∉ D → τ c = sosSpin h c)
    (b : Bool) (x : Cube) (hx : squareOfCube x ∈ D)
    (hpath : ∃ y, footprintPhasePath σ b x y ∧ footprintPhaseTail σ b y) :
    ∃ y, footprintPhasePath τ b x y ∧ footprintPhaseTail τ b y := by
  have hmem (v : Square) (hv : v ∈ D) : v ∈ nbhd1 D := by
    change sInf ((fun w => (sqStarDist v w : WithTop ℕ)) '' D) ≤ 1
    apply (sInf_le (Set.mem_image_of_mem _ hv)).trans
    simp [sqStarDist_eq_supDist]
  have heqD : ∀ c, squareOfCube c ∈ D → σ c = τ c := fun c hc => heq c (hmem _ hc)
  obtain ⟨y, hp, hy⟩ := hpath
  rcases phasePath_split hx hp with ⟨pD, hyD⟩ | ⟨q, z, pD, hqD, hqb, hzb, hqz, hzD⟩
  · refine ⟨y, phasePath_transfer pD heqD, phaseTail_transfer σ τ b y ?_ hy⟩
    intro k
    exact heqD _ hyD
  · have hzN : squareOfCube z ∈ nbhd1 D := by
      have hproj := starAdj_squareProjection hqz
      have hdist : sqStarDist (squareOfCube z) (squareOfCube q) ≤ 1 := by
        rcases hproj with he | he
        · simp [he, sqStarDist_eq_supDist]
        · have hstar : SqStarAdj (squareOfCube z) (squareOfCube q) := by
            exact (show sqStarGraph.Adj (squareOfCube q) (squareOfCube z) from he).symm
          rw [sqStarDist_eq_supDist, hstar.2]
      change sInf ((fun v => (sqStarDist (squareOfCube z) v : WithTop ℕ)) ''
        D) ≤ 1
      exact (sInf_le (Set.mem_image_of_mem _ hqD)).trans (by exact_mod_cast hdist)
    have hqτ : τ q = b := (heqD q hqD).symm.trans hqb
    have hzτ : τ z = b := (heq z hzN).symm.trans hzb
    exact ⟨z, (phasePath_transfer pD heqD).tail ⟨hqτ, hzτ, hqz⟩,
      phaseTail_graph τ h D hout b z hzD hzτ⟩


end
end TiltedIsing.Impl.RG
