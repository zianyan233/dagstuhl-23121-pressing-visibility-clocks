import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases

open Finset
namespace Clocks

abbrev Paint := ℕ → Fin 3
abbrev Clock := ℕ → ℕ

def visible (t : Clock) (i j : ℕ) : Prop :=
  ∀ k, i < k → k < j → t k < min (t i) (t j)

def Safe (t : Clock) (ban : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ i j, a ≤ i → i < j → j ≤ b → visible t i j → ¬ban i j

def Inside (t : Clock) (ban : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ i j, a ≤ i → i < j → j ≤ b → i ≠ a ∨ j ≠ b → visible t i j → ¬ban i j

variable {t : Clock} {ban : ℕ → ℕ → Prop} {a b j s n : ℕ}

theorem noCross {u v : ℕ} (hu : a < u) (huj : u < j) (hv : j < v)
    (h : visible t a j) (g : visible t u v) : False := by
  have := h u hu huj
  have := g j huj hv
  omega

theorem cap : visible t a b ↔
    ∀ u, a < u → u < b → t u < t a ∧ t u < t b := by
  simp [visible, lt_min_iff]

theorem outer (h : a < b) : Safe t ban a b ↔
    Inside t ban a b ∧ ¬(ban a b ∧ visible t a b) := by
  constructor
  · intro g
    exact ⟨fun i j hi hj hb _ => g i j hi hj hb,
      fun ⟨p,q⟩ => g _ _ le_rfl h le_rfl q p⟩
  · rintro ⟨g,e⟩ i j hi hj hb v f
    by_cases p : i = a ∧ j = b
    · obtain ⟨rfl,rfl⟩ := p
      exact e ⟨f,v⟩
    exact g i j hi hj hb (by omega) v f

def Failure (t : Clock) (ban : ℕ → ℕ → Prop) (a b j : ℕ) : Prop :=
  a < j ∧ j < b ∧ ban a j ∧ visible t a j ∧ Inside t ban a j ∧ Safe t ban j b

theorem firstBad : (Safe t ban (a+1) b ∧ ¬Inside t ban a b) ↔
    ∃! j, Failure t ban a b j := by
  classical
  constructor
  · rintro ⟨good,bad⟩
    have ex : ∃ j, a < j ∧ j < b ∧ ban a j ∧ visible t a j := by
      by_contra h
      apply bad
      intro i j hi hj hb proper v f
      by_cases e : i = a
      · subst i; exact h ⟨j,hj,by omega,f,v⟩
      exact good i j (by omega) hj hb v f
    let k := Nat.find ex
    obtain ⟨ak,kb,f,v⟩ := Nat.find_spec ex
    change a < k at ak
    change k < b at kb
    have left : Inside t ban a k := by
      intro i j hi hj hk proper w p
      by_cases e : i = a
      · subst i
        exact Nat.find_min ex (show j < k by omega) ⟨hj,by omega,p,w⟩
      exact good i j (by omega) hj (by omega) w p
    refine ⟨k, ⟨ak,kb,f,v,left,fun i j hi => good i j (by omega)⟩, ?_⟩
    rintro j ⟨aj,jb,p,w,g,_⟩
    have le : k ≤ j := Nat.find_min' ex ⟨aj,jb,p,w⟩
    by_contra ne
    exact g a k le_rfl ak le (by omega) v f
  · rintro ⟨j,⟨aj,jb,f,v,g,r⟩,_⟩
    refine ⟨?_, fun h => h a j le_rfl aj jb.le (by omega) v f⟩
    intro u w au uw wb z p
    by_cases e : w ≤ j
    · exact g u w (by omega) uw e (by omega) z p
    by_cases d : j ≤ u
    · exact r u w d uw wb z p
    exact noCross au (by omega) (by omega) v z

def adj (t : Clock) (s i j : ℕ) : Prop :=
  i < j ∧ s ≤ t i ∧ s ≤ t j ∧ ∀ k, i < k → k < j → t k < s

def Proper (c : Paint) (t : Clock) (n s : ℕ) : Prop :=
  ∀ i j, j ≤ n+1 → adj t s i j → c i ≠ c j

theorem thresholds (c : Paint) (bound : ∀ i, i ≤ n+1 → t i ≤ n) :
    Safe t (fun i j => c i = c j) 0 (n+1) ↔ ∀ s ≤ n, Proper c t n s := by
  constructor
  · rintro h s _ i j hj ⟨ij,si,sj,g⟩
    apply h i j (by omega) ij hj
    intro k hk kj
    exact lt_of_lt_of_le (g k hk kj) (le_min si sj)
  · intro h i j _ ij hj v
    exact h _ (le_trans (min_le_right _ _) (bound _ hj)) i j hj
      ⟨ij,min_le_left _ _,min_le_right _ _,v⟩

theorem toggle3 (x a b c : Fin 3) (xa : x ≠ a) (ab : a ≠ b)
    (bc : b ≠ c) (ac : a ≠ c) : (x ≠ c ↔ ¬(x ≠ b)) := by
  omega

structure Schedule (n : ℕ) (t : Clock) : Prop where
  left : t 0 = n
  right : t (n+1) = n
  one : ∀ s < n, ∃! i, i ≤ n+1 ∧ t i = s

theorem neighbors (h : Schedule n t) (hs : s < n) (hj : j ≤ n+1) (e : t j = s) :
    ∃ i k, k ≤ n+1 ∧ adj t s i j ∧ adj t s j k := by
  have := h.left
  have := h.right
  have jl : 0 < j := by by_contra p; have : j = 0 := (by omega); subst j; omega
  have jr : j < n+1 := by by_contra p; have : j = n+1 := (by omega); subst j; omega
  let l := (range j).filter (fun i => s ≤ t i)
  let r := (range (n+2)).filter (fun k => j < k ∧ s ≤ t k)
  have lh : l.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr jl,by omega⟩⟩
  have rh : r.Nonempty := ⟨n+1,mem_filter.mpr ⟨mem_range.mpr (by omega),jr,by omega⟩⟩
  obtain ⟨u,v⟩ := mem_filter.mp (l.max'_mem lh)
  obtain ⟨p,q,w⟩ := mem_filter.mp (r.min'_mem rh)
  refine ⟨l.max' lh,r.min' rh,Nat.le_of_lt_succ (mem_range.mp p),
    ⟨mem_range.mp u,v,e.ge,?_⟩,⟨q,e.ge,w,?_⟩⟩
  · intro i il ij
    by_contra! g
    exact (not_le.mpr il) (l.le_max' i (mem_filter.mpr ⟨mem_range.mpr ij,g⟩))
  · intro i ji ir
    by_contra! g
    exact (not_le.mpr ir) (r.min'_le i (mem_filter.mpr
      ⟨mem_range.mpr (lt_trans ir (mem_range.mp p)),ji,g⟩))

variable {c : Paint} {B : ℕ → ℕ → Prop}

-- A trace records black status before each step; no legality assumed.
def Updates (n : ℕ) (t : Clock) (B : ℕ → ℕ → Prop) : Prop :=
  ∀ s < n, ∀ i j k, k ≤ n+1 → adj t s i j → adj t s j k → s < t j →
    (B (s+1) j ↔ if t i = s ∨ t k = s then ¬ B s j else B s j)

def Agrees (c : Paint) (B : ℕ → ℕ → Prop) (t : Clock) (n s : ℕ) : Prop :=
  ∀ i j k, k ≤ n+1 → adj t s i j → adj t s j k → (B s j ↔ c i ≠ c k)

def Legal (B : ℕ → ℕ → Prop) (t : Clock) (n s : ℕ) : Prop :=
  ∀ j ≤ n+1, t j = s → B s j

lemma other (h : Schedule n t) (hs : s < n) (ha : a ≤ n+1) (hb : b ≤ n+1)
    (p : a ≠ b) (e : t a = s) : t b ≠ s :=
  fun u => p ((h.one s hs).unique ⟨ha,e⟩ ⟨hb,u⟩)

lemma split (h : Schedule n t) (hs : s < n) (hb : b ≤ n+1)
    (ab : adj t (s+1) a b) :
    adj t s a b ∨ ∃ j, t j = s ∧ adj t s a j ∧ adj t s j b := by
  obtain ⟨lt,u,v,g⟩ := ab
  by_cases p : ∃ j, a < j ∧ j < b ∧ t j = s
  · obtain ⟨j,aj,jb,e⟩ := p
    right
    refine ⟨j,e,⟨aj,by omega,e.ge,?_⟩,⟨jb,e.ge,by omega,?_⟩⟩
    · intro k ak kj
      have := g k ak (by omega)
      have := other h hs (by omega) (by omega) (show j ≠ k by omega) e
      omega
    · intro k jk kb
      have := g k (by omega) kb
      have := other h hs (by omega) (by omega) (show j ≠ k by omega) e
      omega
  · left
    refine ⟨lt,by omega,by omega,?_⟩
    intro k ak kb
    have := g k ak kb
    have ne : t k ≠ s := fun e => p ⟨k,ak,kb,e⟩
    omega

lemma join (h : Schedule n t) (hs : s < n) (hb : b ≤ n+1)
    (e : t j = s) (l : adj t s a j) (r : adj t s j b) : adj t (s+1) a b := by
  obtain ⟨aj,sa,_,g⟩ := l
  obtain ⟨jb,_,sb,f⟩ := r
  have := other h hs (by omega) (by omega) (show j ≠ a by omega) e
  have := other h hs (by omega) hb (show j ≠ b by omega) e
  refine ⟨by omega,by omega,by omega,?_⟩
  intro k ak kb
  rcases lt_trichotomy k j with p | p | p
  · exact Nat.lt_succ_of_lt (g k ak p)
  · subst k; omega
  · exact Nat.lt_succ_of_lt (f k p kb)

theorem legalStep (h : Schedule n t) (hs : s < n) (p : Proper c t n s)
    (m : Agrees c B t n s) : Legal B t n s ↔ Proper c t n (s+1) := by
  constructor
  · intro legal i k hk g
    rcases split h hs hk g with d | ⟨u,e,l,r⟩
    · exact p _ _ hk d
    · exact (m _ _ _ hk l r).mp (legal u (le_trans r.1.le hk) e)
  · intro q u hu e
    obtain ⟨i,k,hk,l,r⟩ := neighbors h hs hu e
    exact (m _ _ _ hk l r).mpr (q _ _ hk (join h hs hk e l r))

theorem advance (h : Schedule n t) (hs : s < n) (p : Proper c t n s)
    (q : Proper c t n (s+1)) (m : Agrees c B t n s) (u : Updates n t B) :
    Agrees c B t n (s+1) := by
  intro i j k hk l r
  have hj := le_trans r.1.le hk
  have sj : s < t j := r.2.1
  have si : s < t i := l.2.1
  have sk : s < t k := r.2.2.1
  rcases split h hs hj l with d | ⟨a,ea,ia,aj⟩ <;>
    rcases split h hs hk r with f | ⟨b,eb,jb,bk⟩
  · rw [u s hs i j k hk d f sj, ite_eq_right (by omega), m i j k hk d f]
  · rw [u s hs i j b (le_trans bk.1.le hk) d jb sj, ite_eq_left (Or.inr eb),
        m i j b (le_trans bk.1.le hk) d jb]
    exact (toggle3 _ _ _ _ (p i j hj d) (p j b (le_trans bk.1.le hk) jb)
      (p b k hk bk) (q j k hk r)).symm
  · rw [u s hs a j k hk aj f sj, ite_eq_left (Or.inl ea), m a j k hk aj f]
    have z := toggle3 (c k) (c j) (c a) (c i) (p j k hk f).symm
      (p a j hj aj).symm (p i a (le_trans aj.1.le hj) ia).symm (q i j hj l).symm
    rw [ne_comm (a := c a), ne_comm (a := c i)]
    exact z.symm
  · exact (other h hs (le_trans aj.1.le hj) (le_trans bk.1.le hk)
      (ne_of_lt (lt_trans aj.1 jb.1)) ea eb).elim

theorem reduction (h : Schedule n t) (bd : ∀ i, i ≤ n+1 → t i ≤ n)
    (p : Proper c t n 0) (m : Agrees c B t n 0) (u : Updates n t B) :
    (∀ s < n, Legal B t n s) ↔ Safe t (fun i j => c i = c j) 0 (n+1) := by
  rw [thresholds c bd]
  constructor
  · intro legal s hs
    suffices Proper c t n s ∧ Agrees c B t n s from this.1
    induction s with
    | zero => exact ⟨p,m⟩
    | succ s ih =>
      obtain ⟨ps,ms⟩ := ih (by omega)
      have q := (legalStep h hs ps ms).mp (legal s hs)
      exact ⟨q, advance h hs ps q ms u⟩
  · intro good s hs
    have matchAt : Agrees c B t n s := by
      induction s with
      | zero => exact m
      | succ s ih =>
        exact advance h (by omega) (good s (by omega)) (good _ (by omega))
          (ih (by omega)) u
    exact (legalStep h hs (good _ hs.le) matchAt).mpr (good _ hs)

-- The actual input bits, indexed from one. Outside [1,n] they are ignored.
def nextColor (x y : Fin 3) (black : Bool) : Fin 3 :=
  if black then ⟨(3-x.val-y.val)%3, Nat.mod_lt _ (by decide)⟩ else x

lemma extend (x y : Fin 3) (v : Bool) (hxy : x ≠ y) :
    y ≠ nextColor x y v ∧ (v = true ↔ x ≠ nextColor x y v) := by
  fin_cases x <;> fin_cases y <;> cases v <;> first | exact (hxy rfl).elim | decide

def pairAt (w : ℕ → Bool) : ℕ → Fin 3 × Fin 3
  | 0 => (0,1)
  | i+1 => let p := pairAt w i; (p.2,nextColor p.1 p.2 (w (i+1)))

def color (w : ℕ → Bool) (i : ℕ) := (pairAt w i).1

theorem encoded (w : ℕ → Bool) (i : ℕ) :
    color w i ≠ color w (i+1) ∧ (w (i+1) = true ↔ color w i ≠ color w (i+2)) := by
  have p : ∀ j, (pairAt w j).1 ≠ (pairAt w j).2 := by
    intro j
    induction j with
    | zero => simp [pairAt]
    | succ j ih => exact (extend _ _ (w (j+1)) ih).1
  exact ⟨p i,(extend _ _ (w (i+1)) (p i)).2⟩

lemma initial {i k : ℕ} (h : adj t 0 i k) : k = i+1 := by
  obtain ⟨ik,_,_,g⟩ := h
  by_contra ne
  have := g (i+1) (by omega) (by omega)
  omega

open Classical in
noncomputable def traceBits (w : ℕ → Bool) (t : Clock) : ℕ → ℕ → Prop
  | 0, j => w j = true
  | s+1, j =>
    if ∃ i k, adj t s i j ∧ adj t s j k ∧ (t i = s ∨ t k = s)
    then ¬traceBits w t s j else traceBits w t s j

lemma uniqueLeft {i u : ℕ} (l : adj t s i j) (r : adj t s u j) : i = u := by
  obtain ⟨ij,si,_,f⟩ := l
  obtain ⟨uj,su,_,g⟩ := r
  rcases lt_trichotomy i u with p | p | p
  · have := f u p uj; omega
  · exact p
  · have := g i p ij; omega

lemma uniqueRight {i u : ℕ} (l : adj t s j i) (r : adj t s j u) : i = u := by
  obtain ⟨ji,_,si,f⟩ := l
  obtain ⟨ju,_,su,g⟩ := r
  rcases lt_trichotomy i u with p | p | p
  · have := g i ji p; omega
  · exact p
  · have := f u ju p; omega

lemma updateTrace (w : ℕ → Bool) : Updates n t (traceBits w t) := by
  classical
  intro s _ i j k _ l r _
  have H : (∃ a b, adj t s a j ∧ adj t s j b ∧ (t a = s ∨ t b = s)) ↔
      t i = s ∨ t k = s := by
    refine ⟨?_,fun p => ⟨i,k,l,r,p⟩⟩
    rintro ⟨a,b,d,f,e⟩
    rwa [uniqueLeft d l, uniqueRight f r] at e
  simp only [traceBits,H]

def stamp {r : ℕ} (f : Fin n → Fin r) (i : ℕ) :=
  if h : 1 ≤ i ∧ i ≤ n then (f ⟨i-1,by omega⟩).val else r

@[simp] lemma stampAt {r : ℕ} (f : Fin n → Fin r) (i : Fin n) :
    stamp f (i.val+1) = (f i).val := by
  simp [stamp,i.isLt]

lemma schedule (f : Fin n → Fin n) (onto : Function.Surjective f) :
    Schedule n (stamp f) := by
  refine ⟨by simp [stamp],by simp [stamp],?_⟩
  intro s hs
  obtain ⟨i,hi⟩ := onto ⟨s,hs⟩
  refine ⟨i.val+1,⟨by omega,by rw [stampAt,hi]⟩,?_⟩
  rintro j ⟨_,e⟩
  unfold stamp at e
  split at e
  · have z := (Finite.injective_iff_surjective.mpr onto)
      ((Fin.ext e : f ⟨j-1,by omega⟩ = ⟨s,hs⟩).trans hi.symm)
    have y := congrArg Fin.val z
    simp only at y
    omega
  · omega

def mono (w : ℕ → Bool) (i j : ℕ) := color w i = color w j
def wins (w : ℕ → Bool) (f : Fin n → Fin n) :=
  ∀ s < n, Legal (traceBits w (stamp f)) (stamp f) n s

theorem play (w : ℕ → Bool) (f : Fin n → Fin n) (onto : Function.Surjective f) :
    wins w f ↔ Safe (stamp f) (mono w) 0 (n+1) := by
  refine reduction (c := color w) (schedule f onto) ?_ ?_ ?_ (updateTrace w)
  · intro i _
    unfold stamp
    split
    · exact (Fin.isLt _).le
    · exact le_rfl
  · intro i j _ h
    rw [initial h]
    exact (encoded w i).1
  · intro i j k _ l r
    rw [initial r,initial l]
    exact (encoded w i).2

variable {r : ℕ}

lemma liftStamp (f : Fin n → Fin r) (e : Fin r ↪o Fin n) (i j : ℕ) :
    stamp (e ∘ f) i < stamp (e ∘ f) j ↔ stamp f i < stamp f j := by
  unfold stamp
  split <;> split
  · exact e.lt_iff_lt
  · exact iff_of_true (Fin.isLt _) (Fin.isLt _)
  · exact iff_of_false (Nat.not_lt.mpr (Fin.isLt _).le) (Nat.not_lt.mpr (Fin.isLt _).le)
  · simp

lemma liftSafe (f : Fin n → Fin r) (e : Fin r ↪o Fin n) :
    Safe (stamp (e ∘ f)) ban 0 (n+1) ↔ Safe (stamp f) ban 0 (n+1) := by
  simp only [Safe,cap,liftStamp]

open scoped Classical
noncomputable def clockCount (ban : ℕ → ℕ → Prop) (n r : ℕ) : ℤ :=
  ∑ f : Fin n → Fin r, if Safe (stamp f) ban 0 (n+1) then 1 else 0

noncomputable def count (w : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ f : Fin n → Fin n, if Function.Surjective f ∧ wins w f then 1 else 0

def uses (f : Fin n → Fin n) (S : Finset (Fin n)) := ∀ i, f i ∈ S

lemma relabel (S : Finset (Fin n)) (ban : ℕ → ℕ → Prop) :
    clockCount ban n S.card =
    ∑ f : Fin n → Fin n, if uses f S ∧ Safe (stamp f) ban 0 (n+1) then (1:ℤ) else 0 := by
  let e := S.orderEmbOfFin (k := S.card) rfl
  let g := fun f : Fin n → Fin S.card => e ∘ f
  unfold clockCount
  have hh : (∑ f : Fin n → Fin n, if uses f S ∧ Safe (stamp f) ban 0 (n+1) then (1:ℤ) else 0)
      = ∑ f ∈ univ.filter (fun f => uses f S), if Safe (stamp f) ban 0 (n+1) then (1:ℤ) else 0 := by
    rw [sum_filter]
    exact sum_congr rfl fun f _ => by by_cases h : uses f S <;> simp [h]
  rw [hh]
  refine sum_bij (fun f _ => g f) ?_ ?_ ?_ ?_
  · intro f _
    exact mem_filter.mpr ⟨mem_univ _,fun i => S.orderEmbOfFin_mem rfl (f i)⟩
  · intro f _ f' _ h
    exact funext fun i => e.injective (congrFun h i)
  · intro f hf
    have h := (mem_filter.mp hf).2
    have ex : ∀ i, ∃ u, e u = f i := by
      intro i
      change f i ∈ Set.range ⇑(S.orderEmbOfFin rfl)
      rw [range_orderEmbOfFin]
      exact h i
    exact ⟨fun i => Classical.choose (ex i),mem_univ _,
      funext fun i => Classical.choose_spec (ex i)⟩
  · intro f _
    simp only [g,liftSafe]

lemma signs (D : Finset (Fin n)) :
    ∑ T ∈ D.powerset, (-1:ℤ)^T.card = if D = ∅ then 1 else 0 := by
  have h := prod_one_add (f := fun _ : Fin n => (-1:ℤ)) D
  simp only [prod_const] at h
  rw [← h]
  by_cases e : D = ∅
  · simp [e]
  · simp [e,card_ne_zero.mpr (nonempty_iff_ne_empty.mpr e)]

lemma cancel (f : Fin n → Fin n) :
    (∑ S ∈ (univ : Finset (Fin n)).powerset,
      if uses f S then (-1:ℤ)^(n-S.card) else 0) =
    if Function.Surjective f then 1 else 0 := by
  let D := univ \ univ.image f
  have d : D = ∅ ↔ Function.Surjective f := by
    rw [show D = _ from rfl,sdiff_eq_empty_iff_subset]
    constructor
    · intro h j
      simpa using (h (mem_univ j))
    · intro h j _
      simpa using (h j)
  have e (S : Finset (Fin n)) : univ \ S ⊆ D ↔ uses f S := by
    constructor
    · intro h i
      by_contra g
      exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨mem_univ _,g⟩))).2 (mem_image_of_mem f (mem_univ i))
    · intro h i hi
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro u
      obtain ⟨j,_,rfl⟩ := mem_image.mp u
      exact (mem_sdiff.mp hi).2 (h j)
  have sign := signs D
  simp only [d] at sign
  rw [← sign, ← sum_filter]
  refine sum_bij (fun S _ => univ \ S) ?_ ?_ ?_ ?_
  · intro S h
    exact mem_powerset.mpr ((e S).mpr (mem_filter.mp h).2)
  · intro S _ T _ h
    have := congrArg (fun U : Finset (Fin n) => univ \ U) h
    simpa using this
  · intro T h
    refine ⟨univ \ T,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),(e _).mp ?_⟩,?_⟩
    · simpa using (mem_powerset.mp h)
    · simp
  · intro S _
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

theorem fullCount (w : ℕ → Bool) (n : ℕ) :
    count w n = ∑ r ∈ range (n+1), n.choose r •
      ((-1:ℤ)^(n-r) * clockCount (mono w) n r) := by
  have h := sum_powerset_apply_card (x := (univ : Finset (Fin n)))
    (fun r => (-1:ℤ)^(n-r) * clockCount (mono w) n r)
  rw [card_univ,Fintype.card_fin] at h
  rw [← h]
  simp_rw [relabel, mul_sum]
  rw [sum_comm]
  unfold count
  refine sum_congr rfl fun f _ => ?_
  by_cases g : Safe (stamp f) (mono w) 0 (n+1)
  · have e : Function.Surjective f ∧ wins w f ↔ Function.Surjective f :=
      ⟨And.left,fun p => ⟨p,(play w f p).mpr g⟩⟩
    simp only [g,and_true,mul_ite,mul_one,mul_zero,e]
    exact (cancel f).symm
  · have e : ¬(Function.Surjective f ∧ wins w f) :=
      fun p => g ((play w f p.1).mp p.2)
    simp [g,e]

-- Interval counts use the compact range 0,...,r-1 and roof r.
noncomputable section
abbrev Fill (a b r : ℕ) := ↥(Ioo a b) → Fin r
def height (x : ℕ) (f : Fill a b r) (i : ℕ) :=
  if h : i ∈ Ioo a b then (f ⟨i,h⟩).val else if i = a then x else r
variable {x z : ℕ}

@[simp] lemma startH (f : Fill a b r) : height x f a = x := by simp [height]
lemma endH (f : Fill a b r) (ab : a < b) : height x f b = r := by
  simp [height,ne_of_gt ab]
lemma midH (f : Fill a b r) (i : ℕ) (ai : a < i) (ib : i < b) :
    height x f i = (f ⟨i,mem_Ioo.mpr ⟨ai,ib⟩⟩).val := by
  simp [height,ai,ib]
lemma boundH (f : Fill a b r) (i : ℕ) (ai : a < i) (ib : i < b) :
    height x f i < r := by rw [midH f i ai ib]; exact Fin.isLt _

def val (p : Prop) : ℤ := if p then 1 else 0

def total (a b r x : ℕ) (P : Clock → Prop) :=
  ∑ f : Fill a b r, val (P (height x f))

def G (ban : ℕ → ℕ → Prop) (a b r x : ℕ) :=
  total a b r x (fun t => Safe t ban a b)
def H (ban : ℕ → ℕ → Prop) (a b r x : ℕ) :=
  total a b r x (fun t => Inside t ban a b)
def P (ban : ℕ → ℕ → Prop) (a b r : ℕ) := H ban a b r r

lemma locality {v : Clock}
    (h : ∀ i, a ≤ i → i ≤ b → t i = v i) :
    (Safe t ban a b ↔ Safe v ban a b) ∧ (Inside t ban a b ↔ Inside v ban a b) := by
  have W : ∀ i j, a ≤ i → i < j → j ≤ b → (visible t i j ↔ visible v i j) := by
    intro i j ai ij jb
    unfold visible
    rw [h i ai (by omega),h j (by omega) jb]
    exact forall_congr' fun k => forall_congr' fun ik => forall_congr' fun kj => by
      rw [h k (by omega) (by omega)]
  constructor
  · exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun ai =>
      forall_congr' fun ij => forall_congr' fun jb => by rw [W i j ai ij jb]
  · exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun ai =>
      forall_congr' fun ij => forall_congr' fun jb => by rw [W i j ai ij jb]

lemma clip {v : Clock}
    (eq : ∀ i, a < i → i < b → t i = v i)
    (u : visible t a b) (w : visible v a b) :
    Inside t ban a b ↔ Inside v ban a b := by
  have W : ∀ i j, a ≤ i → i < j → j ≤ b → (visible t i j ↔ visible v i j) := by
    intro i j ai ij jb
    rw [cap,cap]
    refine forall_congr' fun k => forall_congr' fun ik => forall_congr' fun kj => ?_
    have e := eq k (by omega) (by omega)
    have := u k (by omega) (by omega)
    have := w k (by omega) (by omega)
    have l : i = a ∨ t i = v i := by
      by_cases q : i = a
      · exact Or.inl q
      exact Or.inr (eq i (by omega) (by omega))
    have d : j = b ∨ t j = v j := by
      by_cases q : j = b
      · exact Or.inl q
      exact Or.inr (eq j (by omega) (by omega))
    rcases l with l | l <;> rcases d with d | d
    · subst i; subst j; omega
    · subst i; omega
    · subst j; omega
    · omega
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun ai =>
    forall_congr' fun ij => forall_congr' fun jb => by rw [W i j ai ij jb]

theorem capped (ab : a < b) (xr : x ≤ r) :
    total a b r x (fun t => visible t a b ∧ Inside t ban a b) = P ban a b x := by
  let lift : Fill a b x → Fill a b r := fun f k => ⟨(f k).val,lt_of_lt_of_le (f k).isLt xr⟩
  have ok (f : Fill a b x) : visible (height x (lift f)) a b := by
    intro i ai ib
    rw [startH,endH _ ab, min_eq_left xr,midH _ i ai ib]
    exact (f _).isLt
  have eq (f : Fill a b x) : Inside (height x (lift f)) ban a b ↔ Inside (height x f) ban a b := by
    apply clip _ (ok f)
    · intro i ai ib
      rw [startH,endH _ ab,min_self]
      exact boundH _ i ai ib
    · intro i ai ib
      rw [midH _ i ai ib,midH _ i ai ib]
  unfold P H total
  have E (f : Fill a b r) : val (visible (height x f) a b ∧ Inside (height x f) ban a b) =
      if visible (height x f) a b then val (Inside (height x f) ban a b) else 0 := by
    by_cases d : visible (height x f) a b <;> simp [val,d]
  simp_rw [E]
  rw [← sum_filter]
  symm
  refine sum_bij (fun f _ => lift f) (fun f _ => mem_filter.mpr ⟨mem_univ _,ok f⟩) ?_ ?_ ?_
  · intro f _ g _ e
    exact funext fun i => Fin.ext (congrArg (@Fin.val r) (congrFun e i))
  · intro f hf
    have h (k : ↥(Ioo a b)) : (f k).val < x := by
      obtain ⟨ai,ib⟩ := mem_Ioo.mp k.2
      have y := (mem_filter.mp hf).2 k ai ib
      rw [startH,midH _ _ ai ib] at y
      exact lt_of_lt_of_le y (min_le_left _ _)
    exact ⟨fun i => ⟨_,h i⟩,mem_univ _,rfl⟩
  · intro f _; rw [eq]

theorem gate (ab : a < b) (xr : x ≤ r) :
    G ban a b r x = H ban a b r x - val (ban a b) * P ban a b x := by
  rw [← capped ab xr]
  unfold G H total
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  dsimp only
  rw [outer ab]
  by_cases u : Inside (height x f) ban a b <;> by_cases v : visible (height x f) a b <;>
    by_cases d : ban a b <;> simp [val,u,v,d]

variable (aj : a < j) (jb : j < b)

def pack (f : Fill a b r) (aj : a < j) (jb : j < b) :
    Fin r × Fill a j r × Fill j b r :=
  (f ⟨j,mem_Ioo.mpr ⟨aj,jb⟩⟩,
   fun i => f ⟨i,mem_Ioo.mpr ⟨(mem_Ioo.mp i.2).1,lt_trans (mem_Ioo.mp i.2).2 jb⟩⟩,
   fun i => f ⟨i,mem_Ioo.mpr ⟨lt_trans aj (mem_Ioo.mp i.2).1,(mem_Ioo.mp i.2).2⟩⟩)

include aj jb in
lemma packBij : Function.Bijective (fun f : Fill a b r => pack f aj jb) := by
  constructor
  · intro f g e
    funext i
    obtain ⟨ai,ib⟩ := mem_Ioo.mp i.2
    rcases lt_trichotomy i.val j with lt | eq | gt
    · exact congrFun (congrArg (fun z => z.2.1) e) ⟨i,mem_Ioo.mpr ⟨ai,lt⟩⟩
    · subst j; exact congrArg Prod.fst e
    · exact congrFun (congrArg (fun z => z.2.2) e) ⟨i,mem_Ioo.mpr ⟨gt,ib⟩⟩
  · rintro ⟨z,l,u⟩
    let f : Fill a b r := fun i =>
      if h : i.val < j then l ⟨i,mem_Ioo.mpr ⟨(mem_Ioo.mp i.2).1,h⟩⟩
      else if h' : j < i.val then u ⟨i,mem_Ioo.mpr ⟨h',(mem_Ioo.mp i.2).2⟩⟩ else z
    refine ⟨f,Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simp [pack,f]
    · funext i
      simp [pack,f,(mem_Ioo.mp i.2).2]
    · funext i
      have h := (mem_Ioo.mp i.2).1
      simp [pack,f,h,not_lt.mpr h.le]

include aj jb in
lemma suffix (f : Fill a b r) :
    Safe (height x f) ban j b ↔
      Safe (height (pack f aj jb).1.val (pack f aj jb).2.2) ban j b := by
  apply (locality _).1
  intro i ji ib
  by_cases e : i = j
  · subst i; rw [midH _ _ aj jb,startH]; rfl
  by_cases d : i = b
  · subst i; rw [endH _ (lt_trans aj jb),endH _ jb]
  rw [midH _ i (by omega) (by omega),midH _ i (by omega) (by omega)]

  rfl
include aj jb in
lemma prefixPiece (f : Fill a b r) :
    let q := pack f aj jb
    let y := height (min x q.1.val) q.2.1
    (visible (height x f) a j ∧ Inside (height x f) ban a j) ↔
    (visible y a j ∧ Inside y ban a j) := by
  let q := pack f aj jb
  let y := height (min x q.1.val) q.2.1
  have d : ∀ i, a < i → i < j → height x f i = y i := by
    intro i ai ij
    unfold y
    rw [midH _ _ ai (lt_trans ij jb),midH _ _ ai ij]
    rfl
  have e : visible (height x f) a j ↔ visible y a j := by
    unfold visible
    refine forall_congr' fun i => forall_congr' fun ai => forall_congr' fun ij => ?_
    rw [d i ai ij,startH,midH _ j aj jb]
    unfold y
    rw [startH,endH _ aj,min_eq_left (show min x q.1.val ≤ r from
      le_trans (min_le_right _ _) q.1.isLt.le)]
    rfl
  constructor
  · rintro ⟨v,h⟩
    exact ⟨e.mp v,(clip d v (e.mp v)).mp h⟩
  · rintro ⟨v,h⟩
    exact ⟨e.mpr v,(clip d (e.mpr v) v).mpr h⟩

lemma valAnd (p q : Prop) : val (p ∧ q) = val p * val q := by
  by_cases h : p <;> simp [val,h]

include aj jb in
theorem conflict :
    total a b r x (fun t => Failure t ban a b j) =
    val (ban a j) * ∑ z : Fin r, P ban a j (min x z.val) * G ban j b r z.val := by
  let L (z : Fin r) (f : Fill a j r) :=
    let y := height (min x z.val) f
    val (visible y a j ∧ Inside y ban a j)
  let R (z : Fin r) (f : Fill j b r) := val (Safe (height z.val f) ban j b)
  let F (q : Fin r × Fill a j r × Fill j b r) :=
    val (ban a j) * (L q.1 q.2.1 * R q.1 q.2.2)
  have e : total a b r x (fun t => Failure t ban a b j) = ∑ q, F q := by
    refine Fintype.sum_equiv (Equiv.ofBijective _ (packBij (r:=r) aj jb)) _ _ ?_
    intro f
    change val (Failure (height x f) ban a b j) = F (pack f aj jb)
    unfold Failure
    simp only [aj,jb,true_and]
    have u := prefixPiece (x:=x) (ban:=ban) aj jb f
    have v := suffix (x:=x) (ban:=ban) aj jb f
    dsimp only at u
    unfold F L R
    simp only [← valAnd,← u,← v,and_assoc]
  rw [e,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type,← capped (r:=r) aj
    (show min x z.val ≤ r from le_trans (min_le_right _ _) z.isLt.le)]
  change (∑ l, ∑ u, val (ban a j) * (L z l * R z u)) =
    val (ban a j) * ((∑ l, L z l) * ∑ u, R z u)
  simp only [sum_mul,mul_sum]
  rw [sum_comm]

theorem baseH : H ban a (a+1) r x = 1 := by
  have : IsEmpty ↥(Ioo a (a+1)) := ⟨fun i => by
    obtain ⟨h,g⟩ := mem_Ioo.mp i.2
    omega⟩
  have ok (t : Clock) : Inside t ban a (a+1) := by
    intro i j ai ij jb e; omega
  simp [H,total,ok,val]

theorem tailTotal (ab : a+1 < b) :
    total a b r x (fun t => Safe t ban (a+1) b) =
    ∑ z : Fin r, G ban (a+1) b r z.val := by
  have : IsEmpty ↥(Ioo a (a+1)) := ⟨fun i => by
    obtain ⟨h,g⟩ := mem_Ioo.mp i.2
    omega⟩
  let R (q : Fin r × Fill a (a+1) r × Fill (a+1) b r) :=
    val (Safe (height q.1.val q.2.2) ban (a+1) b)
  have e : total a b r x (fun t => Safe t ban (a+1) b) = ∑ q, R q := by
    refine Fintype.sum_equiv (Equiv.ofBijective _ (packBij (r:=r) (Nat.lt_succ_self a) ab)) _ _ ?_
    intro f
    exact congrArg val (propext (suffix (x:=x) (ban:=ban) (Nat.lt_succ_self a) ab f))
  rw [e,Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type]
  simp [R,G,total]

lemma subtractOne :
    val (Inside t ban a b) = val (Safe t ban (a+1) b) -
      ∑ j ∈ Ioo a b, val (Failure t ban a b j) := by
  by_cases h : Safe t ban (a+1) b ∧ ¬Inside t ban a b
  · obtain ⟨j,f,u⟩ := firstBad.mp h
    rw [sum_eq_single_of_mem j (mem_Ioo.mpr ⟨f.1,f.2.1⟩)]
    · simp [val,h.1,h.2,f]
    · intro i _ ne
      exact ite_eq_right (fun p => ne (u i p))
  · have e : Inside t ban a b ↔ Safe t ban (a+1) b := by
      constructor
      · intro g i j ai ij jb
        exact g i j (by omega) ij jb (by omega)
      · exact fun g => Classical.byContradiction fun d => h ⟨g,d⟩
    have zero (j : ℕ) : ¬Failure t ban a b j := by
      rintro ⟨aj,jb,p,v,g,r⟩
      have z : Safe t ban (a+1) b := by
        intro i k ai ik kb w d
        by_cases l : k ≤ j
        · exact g i k (by omega) ik l (by omega) w d
        by_cases m : j ≤ i
        · exact r i k m ik kb w d
        exact noCross ai (by omega) (by omega) v w
      exact e.mpr z a j le_rfl aj jb.le (by omega) v p
    simp [val,zero,e]

theorem recurrence (ab : a+1 < b) :
    H ban a b r x = (∑ z : Fin r, G ban (a+1) b r z.val) -
      ∑ j ∈ Ioo a b, val (ban a j) *
        ∑ z : Fin r, P ban a j (min x z.val) * G ban j b r z.val := by
  rw [← tailTotal (x:=x) ab]
  unfold H total
  simp_rw [subtractOne]
  rw [sum_sub_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  exact conflict (mem_Ioo.mp hj).1 (mem_Ioo.mp hj).2

def embed (f : Fin n → Fin r) : Fill 0 (n+1) r :=
  fun i => f ⟨i.val-1,by clear aj jb; obtain ⟨_,_⟩ := mem_Ioo.mp i.2; omega⟩

theorem top (ban : ℕ → ℕ → Prop) (n r : ℕ) :
    clockCount ban n r = G ban 0 (n+1) r r := by
  have h : Function.Bijective (fun f : Fin n → Fin r => embed f) := by
    constructor
    · intro f g e
      funext i
      have d := congrFun e ⟨i.val+1,mem_Ioo.mpr ⟨by omega,by omega⟩⟩
      simpa [embed] using d
    · intro f
      refine ⟨fun i => f ⟨i.val+1,mem_Ioo.mpr ⟨by omega,by omega⟩⟩,?_⟩
      funext i
      apply congrArg f
      apply Subtype.ext
      have := (mem_Ioo.mp i.2).1
      dsimp
      omega
  unfold clockCount G total
  refine Fintype.sum_equiv (Equiv.ofBijective _ h) _ _ ?_
  intro f
  have e : stamp f = height r (embed f) := by
    funext i
    by_cases p : 1 ≤ i ∧ i ≤ n
    · rw [midH _ i (by omega) (by omega)]
      simp [stamp,p,embed]
    · have q : i ∉ Ioo 0 (n+1) := by rw [mem_Ioo]; omega
      simp [stamp,height,p,q]
  change val (Safe (stamp f) ban 0 (n+1)) = val (Safe (height r (embed f)) ban 0 (n+1))
  rw [e]

theorem answer (w : ℕ → Bool) (n : ℕ) :
    count w n = ∑ r ∈ range (n+1), n.choose r •
      ((-1:ℤ)^(n-r) * G (mono w) 0 (n+1) r r) := by
  simp_rw [fullCount,top]

-- Any implementation filling just the finite triangular domain suffices.
abbrev Table := ℕ → ℕ → ℕ → ℕ → ℤ
structure Rules (ban : ℕ → ℕ → Prop) (n : ℕ) (g h : Table) : Prop where
  base : ∀ a r x, a ≤ n → x ≤ r → r ≤ n → h a (a+1) r x = 1
  step : ∀ a b r x, a+1 < b → b ≤ n+1 → x ≤ r → r ≤ n →
    h a b r x = (∑ z : Fin r, g (a+1) b r z.val) -
      ∑ j ∈ Ioo a b, val (ban a j) *
        ∑ z : Fin r, h a j (min x z.val) (min x z.val) * g j b r z.val
  close : ∀ a b r x, a < b → b ≤ n+1 → x ≤ r → r ≤ n →
    g a b r x = h a b r x - val (ban a b) * h a b x x

theorem consistent : Rules ban n (G ban) (H ban) :=
  ⟨fun _ _ _ _ _ _ => baseH, fun _ _ _ _ ab _ _ _ => recurrence ab,
    fun _ _ _ _ ab _ xr _ => gate ab xr⟩

theorem correct {g h : Table} (rule : Rules ban n g h)
    (ab : a < b) (bn : b ≤ n+1) (xr : x ≤ r) (rn : r ≤ n) :
    g a b r x = G ban a b r x ∧ h a b r x = H ban a b r x := by
  suffices main : ∀ d a b, b-a ≤ d → a < b → b ≤ n+1 →
      ∀ r x, x ≤ r → r ≤ n → g a b r x = G ban a b r x ∧ h a b r x = H ban a b r x from
    main (b-a) a b le_rfl ab bn r x xr rn
  intro d
  induction d with
  | zero => intro a b hlt hab; omega
  | succ d ih =>
    intro a b width lt bd
    have partialEq (r x : ℕ) (xr : x ≤ r) (rn : r ≤ n) :
        h a b r x = H ban a b r x := by
      by_cases short : b = a+1
      · subst b
        rw [rule.base a r x (by omega) xr rn, baseH]
      have long : a+1 < b := by omega
      rw [rule.step _ _ _ _ long bd xr rn, recurrence long]
      congr 1
      · exact sum_congr rfl fun z _ => (ih (a+1) b (by omega) long bd r z z.isLt.le rn).1
      · refine sum_congr rfl fun j hj => ?_
        obtain ⟨aj,jb⟩ := mem_Ioo.mp hj
        congr 1
        refine sum_congr rfl fun z _ => ?_
        unfold P
        rw [(ih a j (by omega) aj (by omega) _ _ le_rfl
          (show min x z.val ≤ n by omega)).2, (ih j b (by omega) jb bd _ _ z.isLt.le rn).1]
    intro r x xr rn
    refine ⟨?_,partialEq r x xr rn⟩
    rw [rule.close _ _ _ _ lt bd xr rn, gate lt xr, partialEq r x xr rn,
      partialEq x x le_rfl (by omega)]
    rfl

theorem algorithm (w : ℕ → Bool) (n : ℕ) {g h : Table} (rule : Rules (mono w) n g h) :
    count w n = ∑ r ∈ range (n+1), n.choose r •
      ((-1:ℤ)^(n-r) * g 0 (n+1) r r) := by
  rw [answer]
  refine sum_congr rfl fun r hr => ?_
  rw [(correct rule (Nat.zero_lt_succ n) le_rfl le_rfl
    (Nat.le_of_lt_succ (mem_range.mp hr))).1]

end
#print axioms noCross
#print axioms firstBad
#print axioms toggle3
#print axioms encoded
#print axioms advance
#print axioms reduction
#print axioms play
#print axioms relabel
#print axioms cancel
#print axioms fullCount
#print axioms clip
#print axioms capped
#print axioms gate
#print axioms packBij
#print axioms conflict
#print axioms baseH
#print axioms tailTotal
#print axioms subtractOne
#print axioms recurrence
#print axioms top
#print axioms answer
#print axioms consistent
#print axioms correct
#print axioms algorithm
end Clocks
