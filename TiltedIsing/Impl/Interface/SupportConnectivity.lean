-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.TwoStepHistory
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprintConnectivity

/-! # Support-restricted quotient paths

§3.2.1 [`sec:sos-histories`]; the proof of Lemma 3.24 [`lem:interface-components`] require paths *inside* the defect support.
The existing `AxisQuotientSqStarConnected` only requires ambient paths.
`axisQuotientSqStarConnected_all` below certifies that its condition holds
for every set, so it cannot discharge this source hypothesis. The restricted
carrier here keeps exactly the existing sites, lattice, and adjacency.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

/-- Paths witnessing star-connectedness of a quotient support must stay
inside that support (§3.2.1 [`sec:sos-histories`]; the proof of Lemma 3.24 [`lem:interface-components`]). -/
def AxisSupportConnected {n Θ₁ Θ₂ : ℕ+} (i : Fin 3)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) : Prop :=
  ∀ q ∈ D, ∀ r ∈ D,
    Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ AxisQuotientSqStarAdj i a b) q r

/-- The unrestricted history field, kept only for the diagnostics below: paths in the
whole quotient torus, which may leave `D`. -/
def AxisAmbientSqStarConnected {n Θ₁ Θ₂ : ℕ+} (i : Fin 3)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) : Prop :=
  ∀ q r, q ∈ D → r ∈ D → Relation.ReflTransGen (AxisQuotientSqStarAdj i) q r

/-- The history field `AxisQuotientSqStarConnected` (paths inside `D`) is
exactly the support-restricted condition. -/
theorem AxisSupportConnected.historyField {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {D : Set (AxisSquareTorus n Θ₁ Θ₂ i)} (hD : AxisSupportConnected i D) :
    AxisQuotientSqStarConnected i D :=
  fun q r hq hr => hD q hq r hr

/-- Forgetting the restriction gives the weaker ambient condition. -/
theorem AxisSupportConnected.ambient {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {D : Set (AxisSquareTorus n Θ₁ Θ₂ i)} (hD : AxisSupportConnected i D) :
    AxisAmbientSqStarConnected i D := by
  intro q r hq hr
  have hp := hD q hq r hr
  induction hp with
  | refl => exact .refl
  | tail _ h ih => exact (ih h.1).tail h.2.2

/-- The distance formula supplies ambient square-lattice paths. -/
theorem sqStarGraph_reachable (a b : Square) : sqStarGraph.Reachable a b := by
  by_cases hab : a = b
  · subst b
    exact .refl _
  · apply SimpleGraph.Reachable.of_dist_ne_zero
    change sqStarDist a b ≠ 0
    rw [sqStarDist_eq_supDist]
    intro hz
    have hx := Nat.eq_zero_of_le_zero ((le_max_left _ _).trans_eq hz)
    have hy := Nat.eq_zero_of_le_zero ((le_max_right _ _).trans_eq hz)
    apply hab
    exact Prod.ext (by omega) (by omega)

/-- Diagnostic certificate: the history connectedness condition without the support restriction is
true for *every* support, because the path may leave it. This theorem is
not a substitute for source connectedness. -/
theorem axisAmbientSqStarConnected_all {n Θ₁ Θ₂ : ℕ+} (i : Fin 3)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) : AxisAmbientSqStarConnected i D := by
  intro q r _ _
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective r
  have hp := (sqStarGraph.reachable_iff_reflTransGen a b).mp (sqStarGraph_reachable a b)
  exact hp.lift (fun x => (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i))
    (fun x y hxy => ⟨x, y, rfl, rfl, hxy⟩)

/-- Star steps are invariant under common translations in the covering plane. -/
theorem sqStarAdj_translate {a b : Square} (hab : SqStarAdj a b) (t : Square) :
    SqStarAdj (a + t) (b + t) := by
  simpa [SqStarAdj, Prod.ext_iff] using hab

/-- Lift a support-restricted quotient path, allowing the final point to be
a deck translate of the requested representative (§3.2.1 [`sec:sos-histories`]).
This works for any sorting direction and for wrapped supports. -/
theorem axisSupport_path_lift {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {D : Set (AxisSquareTorus n Θ₁ Θ₂ i)}
    {q r : AxisSquareTorus n Θ₁ Θ₂ i}
    (hp : Relation.ReflTransGen
      (fun a b => a ∈ D ∧ b ∈ D ∧ AxisQuotientSqStarAdj i a b) q r)
    (a : Square) (ha : (QuotientAddGroup.mk a : AxisSquareTorus n Θ₁ Θ₂ i) = q)
    (_haD : q ∈ D) :
    ∃ b : Square, (QuotientAddGroup.mk b : AxisSquareTorus n Θ₁ Θ₂ i) = r ∧
      Relation.ReflTransGen (fun x y => x ∈ axisSupportLift i D ∧
        y ∈ axisSupportLift i D ∧ SqStarAdj x y) a b := by
  induction hp with
  | refl => exact ⟨a, ha, .refl⟩
  | @tail u v hp huv ih =>
    obtain ⟨b, hb, hab⟩ := ih
    obtain ⟨x, y, hx, hy, hxy⟩ := huv.2.2
    let t := b - x
    have ht : (QuotientAddGroup.mk t : AxisSquareTorus n Θ₁ Θ₂ i) = 0 := by
      change (QuotientAddGroup.mk' _ (b - x)) = 0
      rw [map_sub]
      change (QuotientAddGroup.mk b : AxisSquareTorus n Θ₁ Θ₂ i) - QuotientAddGroup.mk x = 0
      rw [hb, hx, sub_self]
    have hy' : (QuotientAddGroup.mk (y + t) : AxisSquareTorus n Θ₁ Θ₂ i) = v := by
      change (QuotientAddGroup.mk' _ (y + t)) = v
      rw [map_add]
      change (QuotientAddGroup.mk y : AxisSquareTorus n Θ₁ Θ₂ i) + QuotientAddGroup.mk t = v
      rw [ht, add_zero, hy]
    have hstep : SqStarAdj b (y + t) := by
      have hs := sqStarAdj_translate hxy t
      have he : x + t = b := by dsimp [t]; abel
      rwa [he] at hs
    refine ⟨y + t, hy', hab.tail ⟨?_, ?_, hstep⟩⟩
    · change (QuotientAddGroup.mk b : AxisSquareTorus n Θ₁ Θ₂ i) ∈ D
      simpa [hb] using huv.1
    · change (QuotientAddGroup.mk (y + t) : AxisSquareTorus n Θ₁ Θ₂ i) ∈ D
      simpa [hy'] using huv.2.1

/-- The correct support condition supplies the lifted-walk hypothesis of
the periodic footprint theorem, without imposing a planar lift. -/
theorem periodicSupportConnected_of_axisSupportConnected {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (hne : D.Nonempty)
    (hD : AxisSupportConnected 0 (D : Set (TransverseTorus n Θ₁ Θ₂))) :
    PeriodicSupportConnected D := by
  refine ⟨hne, ?_⟩
  intro a b
  obtain ⟨c, hc, hp⟩ := axisSupport_path_lift
    (hD _ a.property _ b.property) a.val rfl a.property
  have hcD : c ∈ periodicSupportLift D := by
    change (QuotientAddGroup.mk c : TransverseTorus n Θ₁ Θ₂) ∈ D
    exact hc.symm ▸ b.property
  refine ⟨⟨c, hcD⟩, hc, ?_⟩
  have liftPath : ∀ {z : Square}, Relation.ReflTransGen
      (fun x y => x ∈ axisSupportLift (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 0 (D : Set (TransverseTorus n Θ₁ Θ₂)) ∧
        y ∈ axisSupportLift (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 0 (D : Set (TransverseTorus n Θ₁ Θ₂)) ∧ SqStarAdj x y) a.val z →
      ∀ hz : z ∈ periodicSupportLift D,
        (sqStarGraph.induce (periodicSupportLift D)).Reachable a ⟨z, hz⟩ := by
    intro z hz
    induction hz with
    | refl => intro _; exact .refl _
    | @tail x y hp hxy ih =>
      intro hy
      exact (ih hxy.1).trans (SimpleGraph.Adj.reachable hxy.2.2)
  exact liftPath hp hcD

/-- The quotient footprint theorem applies directly to the
support-restricted carrier, including noncontractible and full-torus
supports (§3.2.1 [`sec:sos-histories`]). -/
theorem periodicFootprintPattern_connected_of_axisSupportConnected {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (hne : D.Nonempty)
    (hD : AxisSupportConnected 0 (D : Set (TransverseTorus n Θ₁ Θ₂))) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D) : Set _)).Connected :=
  periodicFootprintPattern_connected φ D
    (periodicSupportConnected_of_axisSupportConnected D hne hD)

/-- Two distinct nonadjacent sites cannot form a connected support. -/
theorem not_axisSupportConnected_pair {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    (q r : AxisSquareTorus n Θ₁ Θ₂ i) (hne : q ≠ r)
    (hno : ¬ AxisQuotientSqStarAdj i q r) : ¬ AxisSupportConnected i ({q, r} : Set _) := by
  intro hconn
  have hp := hconn q (by simp) r (by simp)
  have hstay : ∀ {s}, Relation.ReflTransGen
      (fun a b => a ∈ ({q, r} : Set _) ∧ b ∈ ({q, r} : Set _) ∧
        AxisQuotientSqStarAdj i a b) q s → s = q := by
    intro s hs
    induction hs with
    | refl => rfl
    | @tail a b hp hab ih =>
      rcases hab.2.1 with hb | hb
      · exact hb
      · exact False.elim (hno (ih ▸ hb ▸ hab.2.2))
  exact hne (hstay hp).symm

/-- A concrete diagnostic on the physical `10 × 10` transverse torus:
the condition without the support restriction accepts two disconnected sites, while the source's
support-restricted condition rejects them. No history API is modified. -/
theorem axisSupportConnected_not_of_ambient :
    ∃ D : Set (AxisSquareTorus 10 1 1 2),
      AxisAmbientSqStarConnected 2 D ∧ ¬ AxisSupportConnected 2 D := by
  let q : AxisSquareTorus 10 1 1 2 := QuotientAddGroup.mk (0, 0)
  let r : AxisSquareTorus 10 1 1 2 := QuotientAddGroup.mk (3, 0)
  have hne : q ≠ r := by
    intro he
    obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
    have hp₁ := congrArg Prod.fst hp
    change p.1 * 10 = 0 - 3 at hp₁
    omega
  have hno : ¬ AxisQuotientSqStarAdj 2 q r := by
    rintro ⟨x, y, hx, hy, hxy⟩
    obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hx
    obtain ⟨s, hs⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hy
    have hp₁ := congrArg Prod.fst hp
    have hs₁ := congrArg Prod.fst hs
    change p.1 * 10 = x.1 - 0 at hp₁
    change s.1 * 10 = y.1 - 3 at hs₁
    have hdist := (le_max_left _ _).trans_eq hxy.2
    have hdist' : (x.1 - y.1).natAbs ≤ 1 := hdist
    omega
  exact ⟨{q, r}, axisAmbientSqStarConnected_all 2 _,
    not_axisSupportConnected_pair q r hne hno⟩

end TiltedIsing.Impl.Interface
