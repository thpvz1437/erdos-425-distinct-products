import Std

namespace Erdos425

set_option autoImplicit false

def IsDistinctProd (N : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ a ∈ A, 0 < a ∧ a ≤ N) ∧
  ∀ a b c d : Nat, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
    a < b → c < d → a * b = c * d → a = c ∧ b = d

def Upper (N k : Nat) : Prop := ∀ A, IsDistinctProd N A → A.length ≤ k
def Exact (N k : Nat) : Prop :=
  Upper N k ∧ ∃ A, IsDistinctProd N A ∧ A.length = k

theorem restrict {N M : Nat} {A B : List Nat} (h : IsDistinctProd N A)
    (hn : N ≤ M) (hd : B.Nodup) (hs : B ⊆ A) : IsDistinctProd M B :=
  ⟨hd, fun a ha => ⟨(h.2.1 a (hs ha)).1, Nat.le_trans (h.2.1 a (hs ha)).2 hn⟩,
    fun a b c d ha hb hc hd' => h.2.2 a b c d (hs ha) (hs hb) (hs hc) (hs hd')⟩

theorem mono_upper {N M k : Nat} (hn : N ≤ M) (h : Upper M k) : Upper N k :=
  fun A ha => h A (restrict ha hn ha.1 fun _ => id)

def agrees (p : Nat × Nat) (a b : Nat) : Prop :=
  a * p.2 = b * p.1

theorem noCrossRectangle {N : Nat} {A : List Nat} (h : IsDistinctProd N A)
    {a b c d : Nat} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a < b) (hcd : c < d)
    (_hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {r : Nat × Nat} (hr : 0 < r.2) (h₁ : agrees r a b) (h₂ : agrees r c d) : False := by
  unfold agrees at h₁ h₂
  have prod : a * d = b * c := by
    apply Nat.eq_of_mul_eq_mul_right hr
    calc
      (a * d) * r.2 = (a * r.2) * d := by ac_rfl
      _ = (b * r.1) * d := by rw [h₁]
      _ = b * (d * r.1) := by ac_rfl
      _ = b * (c * r.2) := by rw [h₂]
      _ = (b * c) * r.2 := by ac_rfl
  by_cases h1 : a < d <;> by_cases h2 : b < c
  · have e := h.2.2 a d b c ha hd hb hc h1 h2 prod
    omega
  · have e := h.2.2 a d c b ha hd hc hb h1 (by omega)
        (by simpa only [Nat.mul_comm c b] using prod)
    omega
  · have e := h.2.2 d a b c hd ha hb hc (by omega) h2
        (by simpa only [Nat.mul_comm d a] using prod)
    omega
  · have e := h.2.2 d a c b hd ha hc hb (by omega) (by omega)
        (by simpa only [Nat.mul_comm d a, Nat.mul_comm c b] using prod)
    omega

def pair (a b : Nat) : Nat × Nat := if a.blt b then (a,b) else (b,a)

def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | a :: as => as.map (pair a) ++ pairs as

theorem mem_pairs {A : List Nat} {a b : Nat} (ha : a ∈ A) (hb : b ∈ A) (hlt : a < b) :
    (a,b) ∈ pairs A := by
  induction A with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    simp only [pairs, List.mem_append, List.mem_map]
    rcases ha with rfl | ha
    · exact Or.inl ⟨b, hb.resolve_left (by omega), by simp [pair,hlt]⟩
    · rcases hb with rfl | hb
      · exact Or.inl ⟨a, ha, by simp [pair, show ¬ b < a by omega]⟩
      · exact Or.inr (ih ha hb)

theorem pairs_mem {A : List Nat} {p : Nat × Nat} (hp : p ∈ pairs A) :
    p.1 ∈ A ∧ p.2 ∈ A := by
  induction A with
  | nil => simp [pairs] at hp
  | cons x xs ih =>
    simp only [pairs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨v,hv,rfl⟩ | hp
    · unfold pair
      split <;> simp [hv]
    · exact ⟨List.mem_cons_of_mem _ (ih hp).1, List.mem_cons_of_mem _ (ih hp).2⟩

theorem pairs_lt {A : List Nat} (hn : A.Nodup) {p : Nat × Nat} (hp : p ∈ pairs A) :
    p.1 < p.2 := by
  induction A with
  | nil => simp [pairs] at hp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hn
    simp only [pairs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨v,hv,rfl⟩ | hp
    · have hne : x ≠ v := fun he => hn.1 (he ▸ hv)
      unfold pair
      split <;> simp only [Nat.blt_eq] at * <;> omega
    · exact ih hn.2 hp

def product (p : Nat × Nat) : Nat := p.1 * p.2

def mergeFuel : Nat → List Nat → List Nat → List Nat
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | f+1, a :: as, b :: bs =>
    if a.ble b then a :: mergeFuel f as (b :: bs) else b :: mergeFuel f (a :: as) bs

theorem mergeFuel_perm (f : Nat) (l r : List Nat) : (mergeFuel f l r).Perm (l ++ r) := by
  induction f generalizing l r with
  | zero => exact List.Perm.refl _
  | succ f ih =>
    cases l with
    | nil => simp [mergeFuel]
    | cons a as =>
      cases r with
      | nil => simp [mergeFuel]
      | cons b bs =>
        simp only [mergeFuel]
        split
        · exact (ih as (b :: bs)).cons a
        · exact ((ih (a :: as) bs).cons b).trans List.perm_middle.symm

def mergePass : List (List Nat) → List (List Nat)
  | l :: r :: rest => mergeFuel (l.length + r.length) l r :: mergePass rest
  | runs => runs

theorem mergePass_perm (runs : List (List Nat)) :
    (mergePass runs).flatten.Perm runs.flatten := by
  induction runs using mergePass.induct with
  | case1 l r rest ih =>
    simp only [mergePass, List.flatten_cons]
    simpa only [List.append_assoc] using (mergeFuel_perm (l.length + r.length) l r).append ih
  | case2 runs h =>
    cases runs with
    | nil => exact List.Perm.refl _
    | cons l rest =>
      cases rest with
      | nil => exact List.Perm.refl _
      | cons r rest => exact False.elim (h l r rest rfl)

def sortRuns : Nat → List (List Nat) → List Nat
  | 0, runs => runs.flatten
  | _+1, [] => []
  | _+1, [l] => l
  | f+1, l :: r :: rest => sortRuns f (mergePass (l :: r :: rest))

theorem sortRuns_perm (f : Nat) (runs : List (List Nat)) : (sortRuns f runs).Perm runs.flatten := by
  induction f generalizing runs with
  | zero => exact List.Perm.refl _
  | succ f ih =>
    cases runs with
    | nil => exact List.Perm.refl _
    | cons l runs =>
      cases runs with
      | nil => simp [sortRuns]
      | cons r rest => exact (ih _).trans (mergePass_perm (l :: r :: rest))

def sortedProducts (A : List Nat) : List Nat :=
  let ps := (pairs A).map product
  sortRuns ps.length (ps.map (fun p => [p]))

theorem sortedProducts_perm (A : List Nat) : (sortedProducts A).Perm ((pairs A).map product) := by
  unfold sortedProducts
  have h := sortRuns_perm ((pairs A).map product).length (((pairs A).map product).map (fun p => [p]))
  have he (L : List Nat) : (L.map (fun p => [p])).flatten = L := by
    induction L with
    | nil => rfl
    | cons a as ih => simp [ih]
  simpa only [he] using h

def increasing : List Nat → Bool
  | a :: b :: rest => a.blt b && increasing (b :: rest)
  | _ => true

theorem increasing_sound {L : List Nat} (h : increasing L = true) :
    List.Pairwise (· < ·) L := by
  induction L with
  | nil => exact .nil
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      simp only [increasing, Bool.and_eq_true, Nat.blt_eq] at h
      have ht := ih h.2
      refine List.pairwise_cons.mpr ⟨?_, ht⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp ht).1 _ hx)

theorem increasing_append {L R : List Nat}
    (hl : increasing L = true) (hr : increasing R = true)
    (h : ∀ a ∈ L.getLast?, ∀ b ∈ R.head?, a < b) : increasing (L ++ R) = true := by
  induction L with
  | nil => exact hr
  | cons a as ih =>
    cases as with
    | nil =>
      cases R with
      | nil => rfl
      | cons b bs =>
        have hab : a < b := h a (by simp) b (by simp)
        simp [increasing, hab, hr]
    | cons b bs =>
      simp only [increasing, Bool.and_eq_true, Nat.blt_eq] at hl
      have ht := ih hl.2 (by simpa using h)
      simpa [increasing, hl.1] using ht

def joinCheck (L R : List Nat) : Bool :=
  match L.getLast?, R.head? with
  | some a, some b => a.blt b
  | _, _ => true

theorem increasing_join {L R : List Nat} (hl : increasing L = true)
    (hr : increasing R = true) (h : joinCheck L R = true) : increasing (L ++ R) = true := by
  apply increasing_append hl hr
  intro a ha b hb
  have ha' : L.getLast? = some a := by simpa [eq_comm] using ha
  have hb' : R.head? = some b := by simpa [eq_comm] using hb
  simpa [joinCheck, ha', hb'] using h

theorem map_product_injective {L : List (Nat × Nat)}
    (h : (L.map product).Nodup) {p q : Nat × Nat}
    (hp : p ∈ L) (hq : q ∈ L) (hEq : product p = product q) : p = q := by
  induction L with
  | nil => simp at hp
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hp with hp | hp <;> rcases List.mem_cons.mp hq with hq | hq
    · exact hp.trans hq.symm
    · apply False.elim ∘ h.1
      rw [← hp, hEq]
      exact List.mem_map_of_mem hq
    · apply False.elim ∘ h.1
      rw [← hq, ← hEq]
      exact List.mem_map_of_mem hp
    · exact ih h.2 hp hq

theorem lower_bound_sound {N : Nat} {A : List Nat}
    (hr : A.all (fun a => (0 : Nat).blt a && a.ble N) = true)
    (hn : A.Nodup) (hs : increasing (sortedProducts A) = true) : IsDistinctProd N A := by
  have hsort := increasing_sound hs
  have hn' : (sortedProducts A).Nodup := hsort.imp (fun h => Nat.ne_of_lt h)
  have hperm := sortedProducts_perm A
  have hprod := hperm.nodup hn'
  refine ⟨hn, ?_, ?_⟩
  · intro a ha
    simpa using List.all_eq_true.mp hr a ha
  · intro a b c d ha hb hc hd hab hcd he
    have hp : (a,b) = (c,d) :=
      map_product_injective hprod (mem_pairs ha hb hab) (mem_pairs hc hd hcd) he
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

def picked (A B : List Nat) : List Nat := B.filter A.contains

theorem mem_picked {A B : List Nat} {x : Nat} : x ∈ picked A B ↔ x ∈ B ∧ x ∈ A := by
  simp [picked]

theorem picked_length_append (A B C : List Nat) :
    (picked A (B ++ C)).length = (picked A B).length + (picked A C).length := by
  simp [picked]

theorem picked_length_flatten (A : List Nat) (B : List (List Nat)) :
    (picked A B.flatten).length = (B.map (fun b => (picked A b).length)).sum := by
  induction B with
  | nil => rfl
  | cons b bs ih => simp [List.flatten_cons, picked_length_append, ih]

def distinctVertices : List Nat → Bool
  | [] => true
  | a :: as => !as.contains a && distinctVertices as

theorem distinctVertices_iff {L : List Nat} : distinctVertices L = true ↔ L.Nodup := by
  induction L with
  | nil => simp [distinctVertices]
  | cons a as ih => simp [distinctVertices, ih]

theorem distinctVertices_sound {L : List Nat} (h : distinctVertices L = true) : L.Nodup :=
  distinctVertices_iff.mp h

structure Problem where
  n : Nat
  core : List Nat
  blocks : List (List Nat)
  ratios : List (Nat × Nat)

def partitionCheck (P : Problem) : Bool :=
  let flat := (P.core :: P.blocks).flatten
  (List.range P.n).all (fun a => flat.contains (a + 1)) && distinctVertices flat &&
  P.ratios.all (fun r => (0 : Nat).blt r.2)

theorem partition_cover {P : Problem} (hp : partitionCheck P = true) {A : List Nat}
    (hA : IsDistinctProd P.n A) :
    A.length ≤ (picked A P.core).length +
      (P.blocks.map (fun b => (picked A b).length)).sum := by
  simp only [partitionCheck, Bool.and_eq_true, distinctVertices_iff] at hp
  have h := hp.1.1
  have hc : A ⊆ picked A (P.core :: P.blocks).flatten := by
    intro a ha
    have hr := hA.2.1 a ha
    have hm : a - 1 ∈ List.range P.n := List.mem_range.mpr (by omega)
    have hf := List.all_eq_true.mp h (a - 1) hm
    rw [show a - 1 + 1 = a by omega] at hf
    exact mem_picked.mpr ⟨List.contains_iff_mem.mp hf, ha⟩
  have hl := hA.1.length_le_of_subset hc
  simpa only [List.flatten_cons, picked_length_append, picked_length_flatten] using hl

theorem partition_disjoint {P : Problem} (hp : partitionCheck P = true) :
    (P.core :: P.blocks).Pairwise (fun a b => ∀ x, x ∈ a → x ∈ b → False) := by
  simp only [partitionCheck, Bool.and_eq_true, distinctVertices_iff] at hp
  have hn := hp.1.2
  clear hp
  generalize (P.core :: P.blocks) = B at hn ⊢
  induction B with
  | nil => exact .nil
  | cons a as ih =>
    rw [List.flatten_cons, List.nodup_append] at hn
    refine List.pairwise_cons.mpr ⟨?_, ih hn.2.1⟩
    intro b hb x hx hx'
    exact hn.2.2 x hx x (List.mem_flatten.mpr ⟨b, hb, hx'⟩) rfl

theorem split_length (N : Nat) (A : List Nat) :
    (A.filter (fun a => decide (a ≤ N))).length +
    (A.filter (fun a => decide (N < a))).length = A.length := by
  induction A with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : a ≤ N
    · have hb : ¬ N < a := by omega
      simp [ha, hb]
      omega
    · have hb : N < a := by omega
      simp [ha, hb]
      omega

theorem mono_step_upper {N M k : Nat} (hn : N ≤ M) (h : Upper N k) :
    Upper M (k + (M - N)) := by
  intro A hA
  let lo := A.filter (fun a => decide (a ≤ N))
  let hi := A.filter (fun a => decide (N < a))
  have hs : lo ⊆ A := fun _ hx => (List.mem_filter.mp hx).1
  have hlo : IsDistinctProd N lo :=
    ⟨hA.1.sublist List.filter_sublist,
      fun a ha => ⟨(hA.2.1 a (hs ha)).1, of_decide_eq_true (List.mem_filter.mp ha).2⟩,
      fun a b c d ha hb hc hd => hA.2.2 a b c d (hs ha) (hs hb) (hs hc) (hs hd)⟩
  have hhi : hi.length ≤ M - N := by
    have hh : hi ⊆ (List.range (M - N)).map (fun a => N + 1 + a) := by
      intro a ha
      have hg := List.mem_filter.mp ha
      have hab := hA.2.1 a hg.1
      have han := of_decide_eq_true hg.2
      exact List.mem_map.mpr ⟨a - (N+1), List.mem_range.mpr (by omega), by omega⟩
    simpa using (hA.1.sublist (List.filter_sublist : hi.Sublist A)).length_le_of_subset hh
  have hlen : lo.length + hi.length = A.length := split_length N A
  have := h lo hlo
  omega

-- Only the product divisibility property of a prime is needed.
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b

def primeCheck (p : Nat) : Bool :=
  (2 : Nat).ble p && (List.range p).all (fun a => a == 0 || p.gcd a == 1)

theorem primeCheck_sound {p : Nat} (h : primeCheck p = true) : Prime p := by
  simp only [primeCheck, Bool.and_eq_true, Nat.ble_eq] at h
  refine ⟨h.1, ?_⟩
  intro a b hd
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · have hr : a % p < p := Nat.mod_lt _ (by omega)
    have hne : a % p ≠ 0 := fun e => ha (Nat.dvd_iff_mod_eq_zero.mpr e)
    have hg := List.all_eq_true.mp h.2 (a % p) (List.mem_range.mpr hr)
    simp only [Bool.or_eq_true, beq_iff_eq] at hg
    have hc : p.Coprime a := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, Nat.gcd_comm (a % p) p]
      exact hg.resolve_left hne
    exact Or.inr (hc.dvd_of_dvd_mul_left hd)

theorem add_isolated {N M p : Nat} {A : List Nat} (hA : IsDistinctProd N A)
    (hn : N < p) (hm : p ≤ M)
    (iso : ∀ a b, 0 < a → a ≤ N → 0 < b → b ≤ N → ¬ p ∣ a * b) :
    IsDistinctProd M (p :: A) := by
  have hp : p ∉ A := fun h => by have := (hA.2.1 p h).2; omega
  refine ⟨List.nodup_cons.mpr ⟨hp,hA.1⟩, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · have := hA.2.1 a ha
      omega
  · intro a b c d ha hb hc hd hab hcd he
    have first (x y : Nat) (hx : x ∈ p :: A) (hy : y ∈ p :: A) (hlt : x < y) : x ∈ A := by
      rcases List.mem_cons.mp hx with ex | hx
      · rcases List.mem_cons.mp hy with ey | hy
        · omega
        · have := (hA.2.1 y hy).2
          omega
      · exact hx
    have ha := first a b ha hb hab
    have hc := first c d hc hd hcd
    rcases List.mem_cons.mp hb with eb | hb <;> rcases List.mem_cons.mp hd with ed | hd
    · rw [eb, ed] at he
      exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) he, eb.trans ed.symm⟩
    · rw [eb] at he
      exact False.elim (iso c d (hA.2.1 c hc).1 (hA.2.1 c hc).2
          (hA.2.1 d hd).1 (hA.2.1 d hd).2 (he ▸ Nat.dvd_mul_left _ _))
    · rw [ed] at he
      exact False.elim (iso a b (hA.2.1 a ha).1 (hA.2.1 a ha).2
          (hA.2.1 b hb).1 (hA.2.1 b hb).2 (he.symm ▸ Nat.dvd_mul_left _ _))
    · exact hA.2.2 a b c d ha hb hc hd hab hcd he

theorem isolated_step_upper {N M p k : Nat} (hn : N < p) (hm : p ≤ M)
    (iso : ∀ a b, 0 < a → a ≤ N → 0 < b → b ≤ N → ¬ p ∣ a * b)
    (h : Upper M k) : Upper N (k - 1) := by
  intro A hA
  have hlen := h (p :: A) (add_isolated hA hn hm iso)
  simp only [List.length_cons] at hlen
  omega

theorem prime_step_upper {N M p k : Nat} (hp : Prime p) (hn : N < p) (hm : p ≤ M)
    (_hdouble : M < 2 * p) (h : Upper M k) : Upper N (k - 1) := by
  apply isolated_step_upper hn hm _ h
  intro a b ha ha' hb hb' hd
  rcases hp.2 a b hd with hd | hd
  · have := Nat.le_of_dvd ha hd
    omega
  · have := Nat.le_of_dvd hb hd
    omega


theorem picked_nodup {A B : List Nat} (hb : B.Nodup) : (picked A B).Nodup :=
  hb.sublist List.filter_sublist

def localCheck (B : List Nat) : Bool :=
  (pairs B).all (fun p => (pairs B).all (fun q => product p != product q || p == q))

theorem localCheck_of_valid {P : Problem} {A B : List Nat}
    (hA : IsDistinctProd P.n A) (hb : B.Nodup) (hs : B ⊆ A) : localCheck B = true := by
  apply List.all_eq_true.mpr
  intro p hp
  apply List.all_eq_true.mpr
  intro q hq
  by_cases he : product p = product q
  · have e := hA.2.2 p.1 p.2 q.1 q.2 (hs (pairs_mem hp).1) (hs (pairs_mem hp).2)
          (hs (pairs_mem hq).1) (hs (pairs_mem hq).2) (pairs_lt hb hp) (pairs_lt hb hq) he
    have eq : p = q := Prod.ext e.1 e.2
    simp [eq]
  · simp [he]

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | a :: rest => let tail := subsets rest; tail ++ tail.map (a :: ·)

theorem picked_option (A B : List Nat) : picked A B ∈ subsets B := by
  induction B with
  | nil => simp [picked, subsets]
  | cons b bs ih =>
    by_cases h : b ∈ A
    · simp only [picked, List.filter_cons, List.contains_iff_mem.mpr h, ↓reduceIte,
        subsets, List.mem_append]
      exact Or.inr (List.mem_map_of_mem ih)
    · have h' : A.contains b = false := Bool.eq_false_iff.mpr
        (fun hb => h (List.contains_iff_mem.mp hb))
      simp only [picked, List.filter_cons, h', Bool.false_eq_true, ↓reduceIte, subsets,
        List.mem_append]
      exact Or.inl ih

def within (r : Nat × Nat) (p : Nat × Nat) : Bool :=
  p.1.blt p.2 && p.1 * r.2 == p.2 * r.1

def buildMask (start : Nat) (ratios : List (Nat × Nat)) (ps : List (Nat × Nat)) : Nat :=
  match ratios with
  | [] => 0
  | r :: rs => (if ps.any (within r) then 1 <<< start else 0) ||| buildMask (start+1) rs ps

def ratioMask (P : Problem) (B : List Nat) : Nat := buildMask 0 P.ratios (pairs B)

theorem mask_source {start i : Nat} {rs ps : List (Nat × Nat)}
    (h : (buildMask start rs ps).testBit i = true) :
    ∃ r, rs[i - start]? = some r ∧ start ≤ i ∧ ps.any (within r) = true := by
  induction rs generalizing start with
  | nil => simp [buildMask] at h
  | cons r rs ih =>
    simp only [buildMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      next ht =>
        simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
          Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        have he : i - start = 0 := h.2
        exact ⟨r, by simp [he], h.1, ht⟩
      next => simp at h
    · obtain ⟨q, hq, hs, hq'⟩ := ih h
      have he : i - start = i - (start + 1) + 1 := by omega
      exact ⟨q, by simpa [he] using hq, by omega, hq'⟩

theorem ratio_source {P : Problem} {B : List Nat} {i : Nat}
    (h : (ratioMask P B).testBit i = true) :
    ∃ r, P.ratios[i]? = some r ∧ ∃ a b, a ∈ B ∧ b ∈ B ∧ a < b ∧ agrees r a b := by
  obtain ⟨r, hr, _, hps⟩ := mask_source h
  obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp hps
  simp only [within, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hc
  exact ⟨r, by simpa using hr, p.1, p.2, (pairs_mem hp).1, (pairs_mem hp).2, hc.1, hc.2⟩

def Sources (P : Problem) (B : List Nat) (m : Nat) : Prop :=
  ∀ i, m.testBit i = true →
    ∃ r, P.ratios[i]? = some r ∧ ∃ a b, a ∈ B ∧ b ∈ B ∧ a < b ∧ agrees r a b

theorem mask_separation {P : Problem} (hp : partitionCheck P = true) {A B C : List Nat}
    {m n : Nat} (hm : Sources P B m) (hn : Sources P C n)
    (hA : IsDistinctProd P.n A) (hb : B ⊆ A) (hc : C ⊆ A)
    (hbc : ∀ x, x ∈ B → x ∉ C) :
    m &&& n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.zero_testBit]
  cases h1 : m.testBit i <;> cases h2 : n.testBit i
  all_goals try rfl
  obtain ⟨r, hr, a,b,ha,hb',hab,h₁⟩ := hm i h1
  obtain ⟨s, hs, c,d,hc',hd,hcd,h₂⟩ := hn i h2
  have he : r = s := Option.some.inj (hr.symm.trans hs)
  subst s
  have hpos := hp
  simp only [partitionCheck, Bool.and_eq_true, distinctVertices_iff] at hpos
  have hmem := List.mem_of_getElem? hr
  have hrpos := Nat.le_of_ble_eq_true (List.all_eq_true.mp hpos.2 r hmem)
  exact False.elim (noCrossRectangle hA (hb ha) (hb hb') (hc hc') (hc hd) hab hcd
    (fun e => hbc a ha (e.symm ▸ hc')) (fun e => hbc a ha (e.symm ▸ hd))
    (fun e => hbc b hb' (e.symm ▸ hc')) (fun e => hbc b hb' (e.symm ▸ hd)) hrpos h₁ h₂)

theorem masks_disjoint {P : Problem} (hp : partitionCheck P = true) {A B C : List Nat}
    (hA : IsDistinctProd P.n A) (hb : B ⊆ A) (hc : C ⊆ A)
    (hbc : ∀ x, x ∈ B → x ∉ C) :
    ratioMask P B &&& ratioMask P C = 0 :=
  mask_separation hp (fun _ => ratio_source) (fun _ => ratio_source) hA hb hc hbc

theorem and_or_zero {a b c : Nat} (h₁ : a &&& c = 0) (h₂ : b &&& c = 0) :
    (a ||| b) &&& c = 0 := by
  simp only [Nat.and_or_distrib_right, h₁, h₂, Nat.zero_or]

inductive Row where
  | empty
  | value (score : Nat)
  | fork (even odd : Row)
  deriving Inhabited

def Row.get : Row → Nat → Option Nat
  | .empty, _ => none
  | .value v, i => if i == 0 then some v else none
  | .fork l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)

def Row.all : Row → (Nat → Nat → Bool) → Bool
  | .empty, _ => true
  | .value v, f => f 0 v
  | .fork l r, f => l.all (fun i => f (2*i)) && r.all (fun i => f (2*i+1))

theorem Row.apply_all {row : Row} {f : Nat → Nat → Bool} (h : row.all f = true)
    {m k : Nat} (hg : row.get m = some k) : f m k = true := by
  induction row generalizing m f with
  | empty => simp [Row.get] at hg
  | value v =>
    unfold Row.get at hg
    split at hg
    next hm =>
      simp only [beq_iff_eq] at hm
      subst m
      simp only [Option.some.injEq] at hg
      subst k
      exact h
    next => contradiction
  | fork l r ihl ihr =>
    simp only [Row.all, Bool.and_eq_true] at h
    unfold Row.get at hg
    split at hg
    next he =>
      have hh := ihl h.1 hg
      simp only [beq_iff_eq] at he
      simpa only [show 2 * (m / 2) = m by omega] using hh
    next he =>
      have hh := ihr h.2 hg
      simp only [beq_iff_eq] at he
      simpa only [show 2 * (m / 2) + 1 = m by omega] using hh

def stepCheck (P : Problem) (B : List Nat) (previous next : Row) : Bool :=
  let opts := ((subsets B).filter localCheck).map (fun s => (ratioMask P s, s.length))
  previous.all (fun m v => opts.all (fun (b,w) =>
    if m &&& b == 0 then
      match next.get (m ||| b) with
      | some k => (v + w).ble k
      | none => false
    else true))

theorem bellman_transition {P : Problem} {B : List Nat} {prev next : Row}
    (h : stepCheck P B prev next = true) {A : List Nat} (hA : IsDistinctProd P.n A)
    (hb : B.Nodup) {m v : Nat} (hm : prev.get m = some v)
    (hd : m &&& ratioMask P (picked A B) = 0) :
    ∃ k, next.get (m ||| ratioMask P (picked A B)) = some k ∧
      v + (picked A B).length ≤ k := by
  have hloc := localCheck_of_valid hA (picked_nodup hb)
    (fun _ hx => (mem_picked.mp hx).2)
  have hm' := List.mem_map_of_mem (f := fun s => (ratioMask P s, s.length))
    (List.mem_filter.mpr ⟨picked_option A B, hloc⟩)
  have h' := List.all_eq_true.mp (Row.apply_all h hm) _ hm'
  simp only [hd, beq_self_eq_true, ↓reduceIte] at h'
  split at h'
  next k he => exact ⟨k, he, Nat.le_of_ble_eq_true h'⟩
  next => contradiction

inductive Bellman (P : Problem) : List (List Nat) → Row → Row → Prop
  | nil (r : Row) : Bellman P [] r r
  | cons {B : List Nat} {bs : List (List Nat)} {r s t : Row} :
      stepCheck P B r s = true → Bellman P bs s t → Bellman P (B :: bs) r t

theorem bellman_sound {P : Problem} (hp : partitionCheck P = true)
    {bs : List (List Nat)} {r t : Row} (h : Bellman P bs r t)
    {A : List Nat} (hA : IsDistinctProd P.n A) {chosen : List Nat} (hch : chosen ⊆ A)
    {used : Nat} (hsources : Sources P chosen used)
    (hnd : ∀ B ∈ bs, B.Nodup)
    (hpair : bs.Pairwise (fun B C => ∀ x, x ∈ B → x ∉ C))
    (hcore : ∀ B ∈ bs, ∀ x, x ∈ chosen → x ∉ B)
    {m v : Nat} (hr : r.get m = some v)
    (hd : ∀ B ∈ bs, m &&& ratioMask P (picked A B) = 0)
    (hc : m &&& used = 0) :
    ∃ m' v', t.get m' = some v' ∧ m' &&& used = 0 ∧
      v + (bs.map (fun b => (picked A b).length)).sum ≤ v' := by
  induction h generalizing m v with
  | nil => exact ⟨m,v,hr,hc,by simp⟩
  | @cons B bs r s t hstep _ ih =>
    obtain ⟨k,hk,hscore⟩ := bellman_transition hstep hA (hnd B (by simp)) hr (hd B (by simp))
    have hpt := List.pairwise_cons.mp hpair
    have hds : ∀ C ∈ bs, (m ||| ratioMask P (picked A B)) &&& ratioMask P (picked A C) = 0 := by
      intro C hC
      apply and_or_zero (hd C (by simp [hC]))
      exact masks_disjoint hp hA (fun _ hx => (mem_picked.mp hx).2)
        (fun _ hx => (mem_picked.mp hx).2)
        (fun x hB hC' => hpt.1 C hC x (mem_picked.mp hB).1 (mem_picked.mp hC').1)
    have hdc : (m ||| ratioMask P (picked A B)) &&& used = 0 := by
      apply and_or_zero hc
      rw [Nat.and_comm]
      exact mask_separation hp hsources (fun _ => ratio_source) hA hch (fun _ hx => (mem_picked.mp hx).2)
        (fun x hx hB => hcore B (by simp) x hx (mem_picked.mp hB).1)
    obtain ⟨m',v',hget,hmask,hbound⟩ := ih (fun B hB => hnd B (by simp [hB]))
      hpt.2 (fun B hB => hcore B (by simp [hB])) hk hds hdc
    exact ⟨m',v',hget,hmask,by simp only [List.map_cons,List.sum_cons]; omega⟩

def Row.maxDisjoint : Row → Nat → Nat
  | .empty, _ => 0
  | .value v, _ => v
  | .fork l r, u =>
    let left := l.maxDisjoint (u / 2)
    if u % 2 == 0 then max left (r.maxDisjoint (u / 2)) else left

theorem Row.get_le_maxDisjoint {row : Row} {m u v : Nat} (h : row.get m = some v)
    (hd : m &&& u = 0) : v ≤ row.maxDisjoint u := by
  induction row generalizing m u with
  | empty => simp [Row.get] at h
  | value w =>
    simp only [Row.get] at h
    split at h
    · exact Nat.le_of_eq (Option.some.inj h).symm
    · contradiction
  | fork l r ihl ihr =>
    have ht := congrArg (fun x : Nat => x >>> 1) hd
    change (m &&& u) >>> 1 = (0 : Nat) >>> 1 at ht
    rw [Nat.shiftRight_and_distrib] at ht
    simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.zero_div] at ht
    simp only [Row.get] at h
    unfold Row.maxDisjoint
    split at h
    next =>
      have hl := ihl h ht
      split
      · exact Nat.le_trans hl (Nat.le_max_left _ _)
      · exact hl
    next hm =>
      have hb := congrArg (fun x : Nat => x.testBit 0) hd
      change (m &&& u).testBit 0 = (0 : Nat).testBit 0 at hb
      rw [Nat.testBit_and] at hb
      simp only [Nat.testBit_zero, Nat.zero_mod, Nat.zero_ne_one, decide_false] at hb
      simp only [beq_iff_eq] at hm
      have hun : u % 2 = 0 := by
        have hm' : m % 2 = 1 := by omega
        simp [hm'] at hb
        omega
      simpa only [hun, beq_self_eq_true, ↓reduceIte] using
        Nat.le_trans (ihr h ht) (Nat.le_max_right (l.maxDisjoint (u / 2)) _)

def bonusCheck (last bonus : Row) : Bool :=
  bonus.all (fun used k => (last.maxDisjoint used).ble k)

theorem outer_bound {P : Problem} (hp : partitionCheck P = true)
    {last : Row} (steps : Bellman P P.blocks (.value 0) last)
    {bonus : Row} (hbonus : bonusCheck last bonus = true)
    {A chosen : List Nat} (hA : IsDistinctProd P.n A) (hchosen : chosen ⊆ A)
    (hcore : chosen ⊆ P.core) {used k : Nat} (hsources : Sources P chosen used)
    (hk : bonus.get used = some k) :
    (P.blocks.map (fun B => (picked A B).length)).sum ≤ k := by
  have hdis := List.pairwise_cons.mp (partition_disjoint hp)
  have hflat := hp
  simp only [partitionCheck, Bool.and_eq_true, distinctVertices_iff] at hflat
  have hnd : ∀ B ∈ P.blocks, B.Nodup := by
    intro B hB
    apply List.Nodup.sublist _ hflat.1.2
    exact List.sublist_flatten_of_mem (List.mem_cons_of_mem _ hB)
  obtain ⟨m,v,hm,hdisj,hv⟩ := bellman_sound hp steps hA hchosen hsources hnd hdis.2
    (fun B hB x hx => hdis.1 B hB x (hcore hx)) (m := 0) (v := 0) (by rfl)
    (by simp) (by simp)
  have hh : last.maxDisjoint used ≤ k := Nat.le_of_ble_eq_true (Row.apply_all hbonus hk)
  have hv' := Row.get_le_maxDisjoint hm hdisj
  omega


structure State where
  chosen : List Nat
  live : List Nat
  bans : List (Nat × Nat)
  deriving BEq, ReflBEq, LawfulBEq

def root (P : Problem) : State := ⟨[], P.core, []⟩

def State.del (s : State) (v : Nat) : State :=
  { s with live := s.live.filter (· != v) }

def State.add (s : State) (v : Nat) : State :=
  if s.chosen.contains v then s else { s.del v with chosen := v :: s.chosen }

def State.ban (s : State) (a b : Nat) : State := { s with bans := (a,b) :: s.bans }

structure Fits (A : List Nat) (P : Problem) (s : State) : Prop where
  chosen : s.chosen ⊆ A
  core : s.chosen ⊆ P.core
  live : s.live ⊆ P.core
  coverage : ∀ x ∈ P.core, x ∈ A → x ∈ s.chosen ∨ x ∈ s.live
  bans : ∀ p ∈ s.bans, p.1 ∈ A → p.2 ∉ A

def Bound (P : Problem) (k : Nat) (s : State) : Prop :=
  ∀ A, IsDistinctProd P.n A → Fits A P s → A.length ≤ k

theorem Fits.del {P : Problem} {A : List Nat} {s : State} (h : Fits A P s)
    {v : Nat} (hv : v ∉ A) : Fits A P (s.del v) :=
  ⟨h.chosen,h.core,fun _ hx => h.live (List.mem_filter.mp hx).1,
    fun x hx ha => (h.coverage x hx ha).imp_right
      (fun hm => List.mem_filter.mpr ⟨hm, by simpa using (show x ≠ v from fun e => hv (e ▸ ha))⟩),
    h.bans⟩

theorem Fits.add {P : Problem} {A : List Nat} {s : State} (h : Fits A P s)
    {v : Nat} (hv : v ∈ A) (hc : v ∈ P.core) : Fits A P (s.add v) := by
  unfold State.add
  split
  · exact h
  · refine ⟨?_, ?_, fun _ hx => h.live (List.mem_filter.mp hx).1, ?_, h.bans⟩
    · intro x hx
      exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hv) (fun hx => h.chosen hx)
    · intro x hx
      exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hc) (fun hx => h.core hx)
    · intro x hx ha
      by_cases e : x = v
      · exact Or.inl (List.mem_cons.mpr (Or.inl e))
      · exact (h.coverage x hx ha).imp (List.mem_cons_of_mem _)
          (fun hm => List.mem_filter.mpr ⟨hm, by simpa using e⟩)

theorem element_branch {P : Problem} {s : State} {k v : Nat}
    (hv : v ∈ s.live) (yes : Bound P k (s.add v)) (no : Bound P k (s.del v)) :
    Bound P k s := by
  intro A hA hs
  by_cases hvA : v ∈ A
  · exact yes A hA (hs.add hvA (hs.live hv))
  · exact no A hA (hs.del hvA)

theorem first_pair_branch {P : Problem} {s : State} {k a b : Nat}
    (ha : a ∈ s.chosen ∨ a ∈ s.live) (hb : b ∈ s.chosen ∨ b ∈ s.live)
    (yes : Bound P k ((s.add a).add b)) (no : Bound P k (s.ban a b)) :
    Bound P k s := by
  intro A hA hs
  by_cases both : a ∈ A ∧ b ∈ A
  · exact yes A hA ((hs.add both.1 (ha.elim (fun h => hs.core h) (fun h => hs.live h))).add
      both.2 (hb.elim (fun h => hs.core h) (fun h => hs.live h)))
  · apply no A hA
    refine ⟨hs.chosen, hs.core, hs.live, hs.coverage, ?_⟩
    intro p hp hpa hpb
    rcases List.mem_cons.mp hp with e | hp
    · rw [e] at hpa hpb
      exact both ⟨hpa,hpb⟩
    · exact hs.bans p hp hpa hpb

inductive Conflict where
  | products (a b c d : Nat)
  | banned (a b : Nat)

def Conflict.check (s : State) (extra : List Nat) : Conflict → Bool
  | .products a b c d => a.blt b && c.blt d && (a * b == c * d) &&
      !(a == c && b == d) && [a,b,c,d].all ((extra ++ s.chosen).contains)
  | .banned a b => s.bans.contains (a,b) && (extra ++ s.chosen).contains a &&
      (extra ++ s.chosen).contains b

theorem Conflict.sound {P : Problem} {A extra : List Nat} {s : State}
    (hA : IsDistinctProd P.n A) (hs : Fits A P s) (hExt : extra ⊆ A) {r : Conflict}
    (hc : r.check s extra = true) : False := by
  have hm : extra ++ s.chosen ⊆ A := fun _ h =>
    (List.mem_append.mp h).elim (fun h => hExt h) (fun h => hs.chosen h)
  cases r with
  | products a b c d =>
    simp only [Conflict.check, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, Bool.not_eq_true']
      at hc
    obtain ⟨⟨⟨⟨hab,hcd⟩,hprod⟩,hne⟩, hmem⟩ := hc
    have hmem' : ∀ x ∈ [a,b,c,d], x ∈ A := fun x hx =>
      hm (List.contains_iff_mem.mp (List.all_eq_true.mp hmem x hx))
    obtain ⟨e1,e2⟩ := hA.2.2 a b c d (hmem' a (by simp)) (hmem' b (by simp))
      (hmem' c (by simp)) (hmem' d (by simp)) hab hcd hprod
    simp [e1, e2] at hne
  | banned a b =>
    simp only [Conflict.check, Bool.and_eq_true, List.contains_iff_mem] at hc
    exact hs.bans (a,b) hc.1.1 (hm hc.1.2) (hm hc.2)

structure Clique where
  vs : List Nat
  refs : List Conflict

def pairChecks (s : State) : List (Nat × Nat) → List Conflict → Bool
  | [], [] => true
  | (a,b) :: ps, r :: rs => r.check s [a,b] && pairChecks s ps rs
  | _, _ => false

theorem pairChecks_sound {P : Problem} {A : List Nat} {s : State}
    (hA : IsDistinctProd P.n A) (hs : Fits A P s)
    {ps : List (Nat × Nat)} {rs : List Conflict} (hc : pairChecks s ps rs = true)
    {a b : Nat} (hp : (a,b) ∈ ps) (ha : a ∈ A) (hb : b ∈ A) : False := by
  induction ps generalizing rs with
  | nil => simp at hp
  | cons p ps ih =>
    rcases p with ⟨x,y⟩
    cases rs with
    | nil => simp [pairChecks] at hc
    | cons r rs =>
      simp only [pairChecks, Bool.and_eq_true] at hc
      rcases List.mem_cons.mp hp with he | hp
      · cases he
        exact Conflict.sound hA hs (by simpa using And.intro ha hb) hc.1
      · exact ih hc.2 hp

def Clique.check (s : State) (cl : Clique) : Bool :=
  distinctVertices cl.vs && pairChecks s (pairs cl.vs) cl.refs

theorem Clique.count {P : Problem} {A : List Nat} {s : State}
    (hA : IsDistinctProd P.n A) (hs : Fits A P s) {cl : Clique}
    (hc : cl.check s = true) : (picked A cl.vs).length ≤ 1 := by
  simp only [Clique.check, Bool.and_eq_true, distinctVertices_iff] at hc
  have hn := picked_nodup (A := A) hc.1
  generalize he : picked A cl.vs = B at hn ⊢
  cases B with
  | nil => decide
  | cons a as =>
    cases as with
    | nil => exact Nat.le_refl 1
    | cons b bs =>
      exfalso
      have ha : a ∈ picked A cl.vs := by simp [he]
      have hb : b ∈ picked A cl.vs := by simp [he]
      obtain ⟨haC,haA⟩ := mem_picked.mp ha
      obtain ⟨hbC,hbA⟩ := mem_picked.mp hb
      have ne : a ≠ b := fun e => (List.nodup_cons.mp hn).1 (by simp [e])
      by_cases hlt : a < b
      · exact pairChecks_sound hA hs hc.2 (mem_pairs haC hbC hlt) haA hbA
      · exact pairChecks_sound hA hs hc.2 (mem_pairs hbC haC (by omega)) hbA haA

def coverCheck (s : State) (cs : List Clique) : Bool :=
  s.live.all ((cs.map Clique.vs).flatten.contains) && cs.all (Clique.check s)

theorem cover_bound {P : Problem} {A : List Nat} {s : State} {cs : List Clique}
    (hp : partitionCheck P = true) (hA : IsDistinctProd P.n A) (hs : Fits A P s)
    (hc : coverCheck s cs = true) : (picked A P.core).length ≤ s.chosen.length + cs.length := by
  simp only [coverCheck, Bool.and_eq_true] at hc
  have hflat := hp
  simp only [partitionCheck, Bool.and_eq_true, distinctVertices_iff, List.flatten_cons,
    List.nodup_append] at hflat
  have hsub : picked A P.core ⊆ s.chosen ++ picked A (cs.map Clique.vs).flatten := by
    intro v hv
    obtain ⟨hvP,hvA⟩ := mem_picked.mp hv
    apply List.mem_append.mpr
    exact (hs.coverage v hvP hvA).imp_right (fun hl => mem_picked.mpr
      ⟨List.contains_iff_mem.mp (List.all_eq_true.mp hc.1 v hl),hvA⟩)
  have hcount := (picked_nodup hflat.1.2.1).length_le_of_subset hsub
  simp only [List.length_append, picked_length_flatten, List.map_map, Function.comp_def] at hcount
  have hcs : (cs.map (fun cl => (picked A cl.vs).length)).sum ≤ cs.length := by
    have hall : ∀ cl ∈ cs, (picked A cl.vs).length ≤ 1 :=
      fun cl hm => Clique.count hA hs (List.all_eq_true.mp hc.2 cl hm)
    clear hc hcount hsub
    induction cs with
    | nil => exact Nat.le_refl 0
    | cons cl cs ih =>
      have h₁ := hall cl (by simp)
      have h₂ := ih (fun cl hm => hall cl (List.mem_cons_of_mem _ hm))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  omega

def deletions (s : State) (ds : List (Nat × Conflict)) : State :=
  ds.foldl (fun t d => t.del d.1) s

theorem deletions_fit {A : List Nat} {P : Problem} {s : State}
    {ds : List (Nat × Conflict)} (hA : IsDistinctProd P.n A) (hs : Fits A P s)
    (hc : ds.all (fun d => d.2.check s [d.1]) = true) :
    Fits A P (deletions s ds) := by
  have hnone : ∀ d ∈ ds, d.1 ∉ A := by
    intro d hd ha
    exact Conflict.sound hA hs (by simpa using ha) (List.all_eq_true.mp hc d hd)
  clear hc
  induction ds generalizing s with
  | nil => exact hs
  | cons d ds ih =>
    exact ih (hs.del (hnone d (by simp))) (fun a ha => hnone a (List.mem_cons_of_mem _ ha))

structure Occupant where
  bit : Nat
  a : Nat
  b : Nat

def Occupant.check (P : Problem) (chosen : List Nat) (o : Occupant) : Bool :=
  match P.ratios[o.bit]? with
  | none => false
  | some r => within r (o.a,o.b) && chosen.contains o.a && chosen.contains o.b

def occupied : List Occupant → Nat
  | [] => 0
  | o :: os => (1 <<< o.bit) ||| occupied os

theorem occupied_sound {P : Problem} {chosen : List Nat} {os : List Occupant}
    (h : os.all (Occupant.check P chosen) = true) : Sources P chosen (occupied os) := by
  intro i hi
  induction os with
  | nil => simp [occupied] at hi
  | cons o os ih =>
    simp only [occupied, Nat.testBit_or, Bool.or_eq_true] at hi
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases hi with hi | hi
    · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at hi
      have e : i = o.bit := by omega
      have hc := h.1
      unfold Occupant.check at hc
      split at hc
      next => contradiction
      next r hr =>
        simp only [within, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq,
          List.contains_iff_mem] at hc
        exact ⟨r, e.symm ▸ hr, o.a, o.b, hc.1.2, hc.2, hc.1.1.1, hc.1.1.2⟩
    · exact ih h.2 hi

inductive Tree where
  | close (r : Conflict)
  | delete (xs : List (Nat × Conflict)) (next : Tree)
  | cover (groups : List Clique) (os : List Occupant)
  | vertex (v : Nat) (yes no : Tree)
  | firstPair (a b : Nat) (yes no : Tree)
  | link (index : Nat)

def Tree.check (P : Problem) (k : Nat) (bonus : Row) (links : List State) :
    Tree → State → Bool
  | .close r, s => r.check s []
  | .delete xs next, s => xs.all (fun d => d.2.check s [d.1]) &&
      next.check P k bonus links (deletions s xs)
  | .cover groups os, s => coverCheck s groups && os.all (Occupant.check P s.chosen) &&
      match bonus.get (occupied os) with
      | some v => (s.chosen.length + groups.length + v).ble k
      | none => false
  | .vertex v yes no, s => s.live.contains v && yes.check P k bonus links (s.add v) &&
      no.check P k bonus links (s.del v)
  | .firstPair a b yes no, s =>
      (s.chosen.contains a || s.live.contains a) && (s.chosen.contains b || s.live.contains b) &&
      yes.check P k bonus links ((s.add a).add b) && no.check P k bonus links (s.ban a b)
  | .link index, s => links[index]? == some s

theorem tree_sound {P : Problem} {k : Nat} {last bonus : Row}
    (hp : partitionCheck P = true) (steps : Bellman P P.blocks (.value 0) last)
    (hb : bonusCheck last bonus = true) {links : List State}
    (hl : ∀ s ∈ links, Bound P k s) {T : Tree} {s : State}
    (hc : T.check P k bonus links s = true) : Bound P k s := by
  induction T generalizing s with
  | close r =>
    intro A hA hs
    exact False.elim (Conflict.sound hA hs (by simp) hc)
  | delete xs next ih =>
    simp only [Tree.check, Bool.and_eq_true] at hc
    exact fun A ha hs => ih hc.2 A ha (deletions_fit ha hs hc.1)
  | cover groups os =>
    simp only [Tree.check, Bool.and_eq_true] at hc
    have chk := hc.2
    split at chk
    next v hv =>
      intro A hA hs
      have hpart := partition_cover hp hA
      have hcore := cover_bound hp hA hs hc.1.1
      have hout := outer_bound hp steps hb hA hs.chosen hs.core (occupied_sound hc.1.2) hv
      have hscore := Nat.le_of_ble_eq_true chk
      omega
    next => contradiction
  | vertex v yes no iy ino =>
    simp only [Tree.check, Bool.and_eq_true, List.contains_iff_mem] at hc
    exact element_branch hc.1.1 (iy hc.1.2) (ino hc.2)
  | firstPair a b yes no iy ino =>
    simp only [Tree.check, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
    exact first_pair_branch hc.1.1.1 hc.1.1.2 (iy hc.1.2) (ino hc.2)
  | link index =>
    have hm : links[index]? = some s := beq_iff_eq.mp hc
    exact hl s (List.mem_of_getElem? hm)

theorem link_none {P : Problem} {k : Nat} : ∀ s ∈ ([] : List State), Bound P k s := by
  simp

theorem link_cons {P : Problem} {k : Nat} {s : State} {links : List State}
    (h : Bound P k s) (hs : ∀ t ∈ links, Bound P k t) :
    ∀ t ∈ s :: links, Bound P k t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

theorem upper_bound_sound {P : Problem} {k : Nat} (h : Bound P k (root P)) : Upper P.n k :=
  fun A hA => h A hA
    ⟨by simp [root], by simp [root], fun _ hx => hx,
      fun _ hx _ => Or.inr hx, by simp [root]⟩

end Erdos425
