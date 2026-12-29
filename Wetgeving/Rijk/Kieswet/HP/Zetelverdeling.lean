import Wetgeving.Rijk.Kieswet.HA.Begrippen

/-!
# Kieswet, hoofdstuk P § 2 en hoofdstuk U § 2: de zetelverdeling

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`).

De verdeling is uitrekenbaar. De kiesdeler is een breuk (art. P 5 rondt niet af). Daarom rekent dit
bestand nergens met de kiesdeler zelf: met `V` stemmen en `n` zetels is de kiesdeler `V / n`, en
"de kiesdeler is `k` maal begrepen in stemcijfer `s`" wordt `k = s · n / V`, naar beneden afgerond. Het
overschot is dan `(s · n) mod V`, in eenheden van `1/n` stem. Zo blijft alles exact.

**Loting.** De wet laat het lot beslissen bij gelijke gemiddelden of overschotten. `lot` geeft elke lijst
een rangnummer; het laagste wint. Is er geen gelijkstand, dan doet `lot` niet mee.

**Interpretatiekeuzes**

* Art. P 10 (meer zetels dan kandidaten) werkt hier meteen door: een lijst zonder vrije kandidaat doet
  niet mee aan een volgende zetel. De tekst verdeelt eerst en laat de zetels daarna overgaan.
* Art. P 8 lid 3 geeft elke lijst hoogstens één zetel "bij deze toewijzing". Zijn er door art. P 10 dan nog
  zetels over, dan gaat het stelsel van de grootste gemiddelden door zonder die grens.
* Art. P 9 neemt de zetel af die het laatst als restzetel is toegewezen aan een andere lijst. Dat is de
  zetel met het kleinste gemiddelde, of zonder gemiddelden die met het kleinste overschot.
-/

namespace Wetgeving.Kieswet

/-- Een lijst, lijstengroep (art. P 3) of stel gelijkluidende lijsten (art. P 2) bij de verdeling. -/
structure Lijst where
  /-- Art. O 5 lid 1: de som van de stemmen op de kandidaten. -/
  stemcijfer : Nat
  /-- Het aantal kandidaten; van belang voor art. P 10. -/
  kandidaten : Nat := 80
  deriving DecidableEq, Repr

/-- De som van de stemcijfers van alle lijsten. -/
def totaalStemmen (ls : List Lijst) : Nat := (ls.map (·.stemcijfer)).sum

/-- Art. P 2, P 3, U 4 en U 5: gelijkluidende lijsten en een lijstengroep gelden als één lijst, met de
stemcijfers samengeteld. -/
@[artikel "P 2", artikel "P 3", artikel "U 4", artikel "U 5"]
def art_P2_P3_samen (stemcijfers : List Nat) (kandidaten : Nat) : Lijst := ⟨stemcijfers.sum, kandidaten⟩

/-- Samentellen verandert het totaal niet. -/
theorem art_P3_totaalGelijk (stemcijfers : List Nat) (k : Nat) :
    totaalStemmen [art_P2_P3_samen stemcijfers k] = totaalStemmen (stemcijfers.map (⟨·, k⟩)) := by
  simp [totaalStemmen, art_P2_P3_samen, Function.comp_def]

/-! ## Art. P 5 en P 6: kiesdeler en volle zetels -/

/-- Art. P 5 (gelijk aan U 7): de kiesdeler als breuk: stemmen en zetels. -/
@[artikel "P 5", artikel "U 7"]
def art_P5_kiesdeler (ls : List Lijst) (n : Nat) : Nat × Nat := (totaalStemmen ls, n)

/-- Het stemcijfer `s` is ten minste `teller/noemer` maal de kiesdeler `V / n`. -/
def haaltDeel (teller noemer V n s : Nat) : Bool := decide (teller * V ≤ noemer * (s * n))

/-- Het aantal stemmen `s` is groter dan `teller/noemer` maal de kiesdeler `V / n`. -/
def bovenDeel (teller noemer V n s : Nat) : Bool := decide (teller * V < noemer * (s * n))

/-- Art. P 6 (gelijk aan U 8): zoveel maal als de kiesdeler in het stemcijfer is begrepen. -/
@[artikel "P 6", artikel "U 8"]
def art_P6_volleZetels (V n s : Nat) : Nat := s * n / V

/-- Het overschot van art. P 8 lid 1, in eenheden van `1/n` stem. -/
def overschot (V n s : Nat) : Nat := s * n % V

/-- Een volle zetel betekent dat de kiesdeler is gehaald, en omgekeerd. -/
theorem art_P6_kiesdelerGehaald (V n s : Nat) (hV : 0 < V) :
    0 < art_P6_volleZetels V n s ↔ haaltDeel 1 1 V n s = true := by
  simp [art_P6_volleZetels, haaltDeel, Nat.div_pos_iff, hV]

/-! ## Restzetels -/

/-- Hoe de restzetels worden verdeeld. -/
inductive Stelsel where
  /-- Art. P 7 en U 9: grootste gemiddelden. `kiesdelerVereist`: art. P 7 lid 2. -/
  | gemiddelden (kiesdelerVereist : Bool)
  /-- Art. P 8 en P 12 lid 5: grootste overschotten. `drempel`: art. P 8 lid 2 (75% van de kiesdeler).
  `eenPerLijst`: art. P 8 lid 3. -/
  | overschotten (drempel eenPerLijst : Bool)
  deriving DecidableEq, Repr

/-- Art. P 7, P 8, U 9 en Y 2: het stelsel per orgaan en aantal zetels. -/
@[artikel "P 7", artikel "P 8", artikel "U 9", artikel "Y 2"]
def stelselVoor (orgaan : Vertegenwoordiging) (n : Nat) : Stelsel :=
  match orgaan with
  | .eersteKamer => .gemiddelden false
  | .tweedeKamer | .europeesParlement =>
      if 19 ≤ n then .gemiddelden true else .overschotten true true
  | _ => if 19 ≤ n then .gemiddelden false else .overschotten true true

/-- De stand tijdens de verdeling. De twee lijsten noemen de ontvangers, de laatste vooraan. -/
structure Stand where
  zetels : List Nat
  opOverschot : List Nat := []
  opGemiddelde : List Nat := []
  deriving DecidableEq, Repr

/-- Zetels van lijst `i`. -/
def Stand.van (t : Stand) (i : Nat) : Nat := t.zetels.getD i 0

/-- Eén zetel erbij voor lijst `i`. -/
def plusEen : List Nat → Nat → List Nat
  | [], _ => []
  | z :: r, 0 => (z + 1) :: r
  | z :: r, i + 1 => z :: plusEen r i

/-- Eén zetel eraf voor lijst `i`. -/
def minEen : List Nat → Nat → List Nat
  | [], _ => []
  | z :: r, 0 => (z - 1) :: r
  | z :: r, i + 1 => z :: minEen r i

/-- De beste van een rij volgens `beter`. -/
def beste (beter : Nat → Nat → Bool) : List Nat → Option Nat
  | [] => none
  | i :: r => match beste beter r with
    | none => some i
    | some j => some (if beter j i then j else i)

theorem beste_mem (beter : Nat → Nat → Bool) (l : List Nat) (i : Nat) (h : beste beter l = some i) :
    i ∈ l := by
  induction l generalizing i with
  | nil => simp [beste] at h
  | cons a r ih =>
    unfold beste at h
    split at h
    · simp_all
    · rename_i j hj
      have := ih j hj
      simp only [Option.some.injEq] at h
      split at h <;> subst h <;> simp_all

theorem beste_none (beter : Nat → Nat → Bool) (l : List Nat) : beste beter l = none ↔ l = [] := by
  cases l with
  | nil => simp [beste]
  | cons a r => unfold beste; split <;> simp

/-- Alles wat de verdeling nodig heeft. -/
structure Opgave where
  lijsten : List Lijst
  /-- Het aantal te verdelen zetels. -/
  n : Nat
  stelsel : Stelsel
  /-- De uitkomst van de loting: bij gelijkstand wint het laagste nummer. -/
  lot : Nat → Nat := id

namespace Opgave

def V (o : Opgave) : Nat := totaalStemmen o.lijsten
def stem (o : Opgave) (i : Nat) : Nat := (o.lijsten.getD i ⟨0, 0⟩).stemcijfer

/-- Art. P 10: de lijst heeft nog een kandidaat zonder zetel. -/
@[artikel "P 10", artikel "U 10"]
def art_P10_kandidaatVrij (o : Opgave) (t : Stand) (i : Nat) : Bool :=
  decide (t.van i < (o.lijsten.getD i ⟨0, 0⟩).kandidaten)

/-- Art. P 7 lid 1: lijst `i` heeft na toewijzing het grootste gemiddelde, of wint de loting. -/
@[artikel "P 7" 1, artikel "U 9"]
def art_P7_beter (o : Opgave) (t : Stand) (i j : Nat) : Bool :=
  let a := o.stem i * (t.van j + 1)
  let b := o.stem j * (t.van i + 1)
  decide (b < a) || (a == b && decide (o.lot i < o.lot j))

/-- Art. P 8 lid 1: lijst `i` heeft het grootste overschot, of wint de loting. -/
@[artikel "P 8" 1]
def art_P8_beter (o : Opgave) (i j : Nat) : Bool :=
  let a := overschot o.V o.n (o.stem i)
  let b := overschot o.V o.n (o.stem j)
  decide (b < a) || (a == b && decide (o.lot i < o.lot j))

/-- De lijsten die aan een voorwaarde voldoen. -/
def kies (o : Opgave) (mag : Nat → Bool) : List Nat := (List.range o.lijsten.length).filter mag

/-- Art. P 7 lid 2: bij de Tweede Kamer moet het stemcijfer de kiesdeler halen. -/
@[artikel "P 7" 2]
def art_P7_magMeedoen (o : Opgave) (kiesdelerVereist : Bool) (t : Stand) (i : Nat) : Bool :=
  o.art_P10_kandidaatVrij t i && (!kiesdelerVereist || haaltDeel 1 1 o.V o.n (o.stem i))

/-- Art. P 8 lid 1 en 2: nog geen zetel op overschot, en ten minste 75% van de kiesdeler. -/
@[artikel "P 8" 2]
def art_P8_magMeedoen (o : Opgave) (drempel : Bool) (t : Stand) (i : Nat) : Bool :=
  o.art_P10_kandidaatVrij t i && !t.opOverschot.contains i &&
    (!drempel || haaltDeel 3 4 o.V o.n (o.stem i))

/-- Art. P 8 lid 3: hoogstens één zetel per lijst volgens de grootste gemiddelden. -/
@[artikel "P 8" 3]
def art_P8_lid3_magMeedoen (o : Opgave) (t : Stand) (i : Nat) : Bool :=
  o.art_P10_kandidaatVrij t i && !t.opGemiddelde.contains i

/-- Wijs een zetel op gemiddelde toe aan de beste van `kandidaten`. -/
def opGemiddelde (o : Opgave) (t : Stand) (mag : Nat → Bool) : Option Stand :=
  (beste (o.art_P7_beter t) (o.kies mag)).map fun i =>
    { t with zetels := plusEen t.zetels i, opGemiddelde := i :: t.opGemiddelde }

/-- Wijs een zetel op overschot toe aan de beste van `kandidaten`. -/
def opOverschot (o : Opgave) (t : Stand) (mag : Nat → Bool) : Option Stand :=
  (beste o.art_P8_beter (o.kies mag)).map fun i =>
    { t with zetels := plusEen t.zetels i, opOverschot := i :: t.opOverschot }

/-- De toewijzing van één restzetel; `none` als geen lijst meer in aanmerking komt. -/
def stap (o : Opgave) (t : Stand) : Option Stand :=
  match o.stelsel with
  | .gemiddelden k => o.opGemiddelde t (o.art_P7_magMeedoen k t)
  | .overschotten d een =>
    match o.opOverschot t (o.art_P8_magMeedoen d t) with
    | some u => some u
    | none =>
      match (if een then o.opGemiddelde t (o.art_P8_lid3_magMeedoen t) else none) with
      | some u => some u
      | none => o.opGemiddelde t (o.art_P10_kandidaatVrij t)

/-- Achtereenvolgens hoogstens `k` restzetels. -/
def verdeel (o : Opgave) : Nat → Stand → Stand
  | 0, t => t
  | k + 1, t => match o.stap t with
    | none => t
    | some u => o.verdeel k u

/-- Art. P 6: de stand vóór de restzetels; volgens art. P 10 niet meer zetels dan kandidaten. -/
@[artikel "P 6"]
def volleZetels (o : Opgave) : Stand :=
  { zetels := o.lijsten.map fun l => min l.kandidaten (art_P6_volleZetels o.V o.n l.stemcijfer) }

/-- Art. P 5–P 8 en P 10: de verdeling vóór art. P 9. -/
@[artikel "P 7", artikel "P 8"]
def zonderP9 (o : Opgave) : Stand :=
  let b := o.volleZetels
  o.verdeel (o.n - b.zetels.sum) b

/-- Art. P 9: de lijst met de volstrekte meerderheid van de stemmen, maar niet van de zetels. -/
@[artikel "P 9"]
def art_P9_benadeeld (o : Opgave) (t : Stand) : Option Nat :=
  (List.range o.lijsten.length).find? fun i =>
    decide (o.V < 2 * o.stem i) && decide (2 * t.van i ≤ o.n) && o.art_P10_kandidaatVrij t i

/-- Art. P 9: de andere lijst die het laatst een restzetel kreeg, dus voor het kleinste gemiddelde of
het kleinste overschot. -/
@[artikel "P 9"]
def art_P9_verliest (t : Stand) (behalve : Nat) : Option Nat :=
  (t.opGemiddelde ++ t.opOverschot).find? fun j => j != behalve && decide (0 < t.van j)

/-- Art. P 9 toegepast. -/
@[artikel "P 9"]
def art_P9_correctie (o : Opgave) (t : Stand) : Stand :=
  match o.art_P9_benadeeld t with
  | none => t
  | some i => match art_P9_verliest t i with
    | none => t
    | some j => { t with zetels := plusEen (minEen t.zetels j) i }

/-- De zetels per lijst na toepassing van art. P 5 tot en met P 10. -/
@[artikel "P 5", artikel "P 6", artikel "P 7", artikel "P 8", artikel "P 9", artikel "P 10"]
def zetels (o : Opgave) : List Nat := (o.art_P9_correctie o.zonderP9).zetels

/-- Moet er bij deze stand worden geloot voor de volgende restzetel op gemiddelde? -/
@[artikel "P 14", artikel "U 14"]
def lotNodigOpGemiddelde (o : Opgave) (t : Stand) (mag : Nat → Bool) : Bool :=
  match beste (o.art_P7_beter t) (o.kies mag) with
  | none => false
  | some i => (o.kies mag).any fun j => j != i && o.stem i * (t.van j + 1) == o.stem j * (t.van i + 1)

end Opgave

/-- De verdeling voor een orgaan. Hoofdstuk U kent geen tegenhanger van art. P 9. -/
@[artikel "P 9", artikel "U 9"]
def zetelverdeling (orgaan : Vertegenwoordiging) (n : Nat) (ls : List Lijst) (lot : Nat → Nat := id) :
    List Nat :=
  let o : Opgave := { lijsten := ls, n := n, stelsel := stelselVoor orgaan n, lot := lot }
  match orgaan with
  | .eersteKamer => o.zonderP9.zetels
  | _ => o.zetels

/-- Art. Pa 25 en Ya 29: bij de kiescolleges gaan zetels zonder kandidaat niet over naar andere lijsten;
zij blijven leeg. -/
@[artikel "Pa 25", artikel "Ya 29"]
def art_Pa25_zetelsKiescollege (n : Nat) (ls : List Lijst) (lot : Nat → Nat := id) : List Nat :=
  let ruim := ls.map fun l => { l with kandidaten := n }
  (zetelverdeling .kiescollegeNietIngezetenen n ruim lot).zipWith (fun z l => min z l.kandidaten) ls

/-! ## Art. P 12–P 13 en U 12–U 13: verdeling binnen een lijstengroep -/

/-- Art. P 12 en P 13 (gelijk aan U 12 en U 13): de zetels van de groep over haar lijsten. De
groepskiesdeler is het stemcijfer van de groep gedeeld door haar zetels; de restzetels gaan naar de
grootste overschotten, zonder drempel. Wat door gebrek aan kandidaten overblijft, volgt de gemiddelden. -/
@[artikel "P 12", artikel "P 13", artikel "U 12", artikel "U 13"]
def art_P12_opgave (groepszetels : Nat) (ls : List Lijst) (lot : Nat → Nat := id) : Opgave :=
  { lijsten := ls, n := groepszetels, stelsel := .overschotten false false, lot := lot }

@[artikel "P 12", artikel "P 13", artikel "U 12", artikel "U 13"]
def art_P12_P13_binnenGroep (groepszetels : Nat) (ls : List Lijst) (lot : Nat → Nat := id) : List Nat :=
  (art_P12_opgave groepszetels ls lot).zonderP9.zetels

/-! ## Er worden nooit te veel zetels verdeeld -/

theorem plusEen_som (l : List Nat) (i : Nat) (h : i < l.length) : (plusEen l i).sum = l.sum + 1 := by
  induction l generalizing i with
  | nil => simp at h
  | cons z r ih =>
    cases i with
    | zero => simp [plusEen]; omega
    | succ i => simp only [plusEen, List.sum_cons]; rw [ih i (by simpa using h)]; omega

theorem plusEen_lengte (l : List Nat) (i : Nat) : (plusEen l i).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons z r ih => cases i <;> simp [plusEen, ih]

theorem minEen_lengte (l : List Nat) (i : Nat) : (minEen l i).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons z r ih => cases i <;> simp [minEen, ih]

theorem minEen_som (l : List Nat) (i : Nat) (h : 0 < l.getD i 0) : (minEen l i).sum + 1 = l.sum := by
  induction l generalizing i with
  | nil => simp at h
  | cons z r ih =>
    cases i with
    | zero => simp at h; simp [minEen]; omega
    | succ i => have := ih i (by simpa using h); simp only [minEen, List.sum_cons]; omega

/-- De volle zetels van art. P 6 zijn samen niet meer dan het aantal te verdelen zetels. -/
theorem art_P6_somHoogstens (ls : List Lijst) (V n : Nat) :
    (ls.map fun l => min l.kandidaten (art_P6_volleZetels V n l.stemcijfer)).sum * V ≤
      totaalStemmen ls * n := by
  induction ls with
  | nil => simp [totaalStemmen]
  | cons l r ih =>
    simp only [totaalStemmen, List.map_cons, List.sum_cons, Nat.add_mul] at ih ⊢
    refine Nat.add_le_add ?_ ih
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right ..)) (Nat.div_mul_le_self ..)

namespace Opgave

theorem volleZetels_som (o : Opgave) : o.volleZetels.zetels.sum ≤ o.n := by
  have h := art_P6_somHoogstens o.lijsten o.V o.n
  by_cases hV : o.V = 0
  · have : o.volleZetels.zetels.sum = 0 := by
      unfold volleZetels
      simp only [hV, art_P6_volleZetels, Nat.div_zero, Nat.min_zero]
      induction o.lijsten <;> simp_all
    omega
  · refine Nat.le_of_mul_le_mul_right ?_ (Nat.pos_of_ne_zero hV)
    rw [Nat.mul_comm o.n]; exact h

theorem volleZetels_lengte (o : Opgave) : o.volleZetels.zetels.length = o.lijsten.length := by simp [volleZetels]

theorem opGemiddelde_som (o : Opgave) (t u : Stand) (mag : Nat → Bool)
    (hl : t.zetels.length = o.lijsten.length) (h : o.opGemiddelde t mag = some u) :
    u.zetels.sum = t.zetels.sum + 1 ∧ u.zetels.length = o.lijsten.length := by
  simp only [opGemiddelde, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  have hm := beste_mem _ _ _ hi
  simp only [kies, List.mem_filter, List.mem_range] at hm
  exact ⟨plusEen_som _ _ (by omega), by simp [plusEen_lengte, hl]⟩

theorem opOverschot_som (o : Opgave) (t u : Stand) (mag : Nat → Bool)
    (hl : t.zetels.length = o.lijsten.length) (h : o.opOverschot t mag = some u) :
    u.zetels.sum = t.zetels.sum + 1 ∧ u.zetels.length = o.lijsten.length := by
  simp only [opOverschot, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  have hm := beste_mem _ _ _ hi
  simp only [kies, List.mem_filter, List.mem_range] at hm
  exact ⟨plusEen_som _ _ (by omega), by simp [plusEen_lengte, hl]⟩

/-- Elke stap wijst precies één zetel toe. -/
theorem stap_som (o : Opgave) (t u : Stand) (hl : t.zetels.length = o.lijsten.length)
    (h : o.stap t = some u) :
    u.zetels.sum = t.zetels.sum + 1 ∧ u.zetels.length = o.lijsten.length := by
  unfold stap at h
  split at h
  · exact opGemiddelde_som o t u _ hl h
  · split at h
    · rename_i v hv; cases h; exact opOverschot_som o t _ _ hl hv
    · split at h
      · rename_i v hv; cases h
        split at hv
        · exact opGemiddelde_som o t _ _ hl hv
        · simp at hv
      · exact opGemiddelde_som o t u _ hl h

/-- Na `k` stappen zijn er `k` zetels bij, of er kwam geen lijst meer in aanmerking. -/
theorem verdeel_som (o : Opgave) (k : Nat) (t : Stand) (hl : t.zetels.length = o.lijsten.length) :
    (o.verdeel k t).zetels.length = o.lijsten.length ∧
    (o.verdeel k t).zetels.sum ≤ t.zetels.sum + k ∧
    ((o.verdeel k t).zetels.sum = t.zetels.sum + k ∨ o.stap (o.verdeel k t) = none) := by
  induction k generalizing t with
  | zero => simp [verdeel, hl]
  | succ k ih =>
    unfold verdeel
    split
    · rename_i h; exact ⟨hl, by omega, .inr h⟩
    · rename_i u h
      obtain ⟨h1, h2⟩ := stap_som o t u hl h
      obtain ⟨a, b, c⟩ := ih u h2
      refine ⟨a, by omega, ?_⟩
      rcases c with c | c
      · exact .inl (by omega)
      · exact .inr c

/-- De correctie van art. P 9 verplaatst een zetel: het totaal blijft gelijk. -/
theorem art_P9_somGelijk (o : Opgave) (t : Stand) (hl : t.zetels.length = o.lijsten.length) :
    (o.art_P9_correctie t).zetels.sum = t.zetels.sum := by
  unfold art_P9_correctie
  split
  · rfl
  · rename_i i hi
    split
    · rfl
    · rename_i j hj
      have h1 := List.mem_of_find?_eq_some hi
      have h2 := List.find?_some hj
      simp only [List.mem_range] at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have h3 := minEen_som t.zetels j h2.2
      simp only
      rw [plusEen_som _ _ (by rw [minEen_lengte]; omega)]; omega

/-- **Nooit meer zetels dan er te verdelen zijn**, en alleen minder als geen lijst meer in aanmerking
komt. -/
theorem zetels_som (o : Opgave) :
    o.zetels.sum ≤ o.n ∧ (o.zetels.sum = o.n ∨ o.stap o.zonderP9 = none) := by
  have hb := o.volleZetels_som
  obtain ⟨a, b, c⟩ := o.verdeel_som (o.n - o.volleZetels.zetels.sum) o.volleZetels o.volleZetels_lengte
  have h9 := o.art_P9_somGelijk o.zonderP9 a
  unfold zetels
  rw [h9]
  unfold zonderP9
  simp only
  refine ⟨by omega, ?_⟩
  rcases c with c | c
  · exact .inl (by omega)
  · exact .inr c

/-- Zonder eis van de kiesdeler blijft een zetel alleen leeg als alle kandidaten al een zetel hebben. -/
theorem stap_none_geenKandidaat (o : Opgave) (t : Stand) (hs : o.stelsel ≠ .gemiddelden true)
    (h : o.stap t = none) (i : Nat) (hi : i < o.lijsten.length) : o.art_P10_kandidaatVrij t i = false := by
  have leeg : ∀ mag : Nat → Bool, o.opGemiddelde t mag = none → mag i = false := by
    intro mag hm
    simp only [opGemiddelde, Option.map_eq_none_iff, beste_none, kies, List.filter_eq_nil_iff,
      List.mem_range] at hm
    simpa using hm i hi
  unfold stap at h
  split at h
  · rename_i k hk
    cases k with
    | true => exact absurd hk hs
    | false => simpa [art_P7_magMeedoen] using leeg _ h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · exact leeg _ h

end Opgave

/-- Art. P 8 lid 2 en H 12–H 14: wie de kiesdeler haalt, haalt ook 75% daarvan. -/
theorem kiesdeler_haaltDrempel (V n s : Nat) (h : haaltDeel 1 1 V n s = true) :
    haaltDeel 3 4 V n s = true := by
  simp only [haaltDeel, decide_eq_true_eq] at h ⊢; omega

/-! ## Toets: de Tweede Kamer van 22 november 2023

De stemcijfers zijn die van de 26 lijsten in de officiële volgorde van grootte (bron voor de cijfers:
<https://nl.wikipedia.org/wiki/Tweede_Kamerverkiezingen_2023>). De uitkomst is de vastgestelde. -/

/-- De stemcijfers van de verkiezing van 22 november 2023. -/
def tweedeKamer2023 : List Lijst :=
  [2450878, 1643073, 1589519, 1343287, 656292, 485551, 345822, 328225, 246765, 235148, 232963, 217270,
    212532, 178802, 71345, 52913, 51043, 44253, 12838, 9117, 5487, 5325, 5122, 4152, 3966, 1038].map (⟨·, 80⟩)

example : totaalStemmen tweedeKamer2023 = 10432726 := by decide

set_option maxRecDepth 20000 in
/-- De wet geeft precies de 150 zetels zoals de Kiesraad die vaststelde. -/
theorem tweedeKamer2023_uitslag : zetelverdeling .tweedeKamer 150 tweedeKamer2023 =
    [37, 25, 24, 20, 9, 7, 5, 5, 3, 3, 3, 3, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

/-! ## Voorbeelden van de bijzondere regels -/

-- Een kleine raad van negen zetels: twee restzetels voor de grootste overschotten; de lijst met 60 stemmen
-- (minder dan 75% van de kiesdeler 100) krijgt niets.
example : zetelverdeling .gemeenteraad 9 [⟨450, 20⟩, ⟨280, 20⟩, ⟨110, 20⟩, ⟨60, 20⟩] = [5, 3, 1, 0] := by
  decide
-- Art. P 9: 505 van de 1000 stemmen is een meerderheid; zonder correctie houdt de lijst 5 van de 10 zetels.
example :
    let o : Opgave := { lijsten := [⟨505, 20⟩, ⟨165, 20⟩, ⟨165, 20⟩, ⟨165, 20⟩], n := 10,
                        stelsel := stelselVoor .gemeenteraad 10 }
    o.zonderP9.zetels = [5, 2, 2, 1] ∧ o.zetels = [6, 2, 1, 1] := by decide
-- Art. P 10: een lijst met één kandidaat krijgt één zetel; de rest gaat over. Bij een kiescollege
-- (art. Pa 25) blijven die zetels leeg.
example : zetelverdeling .gemeenteraad 9 [⟨600, 1⟩, ⟨300, 20⟩] = [1, 8] ∧
    art_Pa25_zetelsKiescollege 9 [⟨600, 1⟩, ⟨300, 20⟩] = [1, 3] := by decide

/-- Een raad van negentien: dertien lijsten met 139 stemmen, een met 70 en een met 23. De kiesdeler is 100. -/
def voorbeeldVersnipperd : List Lijst := (List.replicate 13 139 ++ [70, 23]).map (⟨·, 40⟩)

set_option maxRecDepth 8000 in
/-- Vanaf negentien zetels kent de raad geen drempel: de lijst met 70 stemmen, minder dan 75% van de
kiesdeler, krijgt hier de eerste restzetel. In een kleinere raad sluit art. P 8 lid 2 dat eerst uit. -/
theorem restzetel_onder75procent :
    haaltDeel 3 4 (totaalStemmen voorbeeldVersnipperd) 19 70 = false ∧
    (zetelverdeling .gemeenteraad 19 voorbeeldVersnipperd).getD 13 0 = 1 := by decide

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Eén stem onder de kiesdeler: in de Staten een zetel, in de Tweede Kamer niet.** Bij duizend stemmen en twintig zetels is de kiesdeler vijftig. De kleine lijst heeft er negenenveertig en
het grootste gemiddelde voor de laatste zetel, maar art. P 7 lid 2 houdt haar buiten de Tweede Kamer. -/
theorem art_P7_lid2_net : zetelverdeling .provincialeStaten 20 [⟨951, 80⟩, ⟨49, 80⟩] = [19, 1] ∧ zetelverdeling .tweedeKamer 20 [⟨951, 80⟩, ⟨49, 80⟩] = [20, 0] ∧
    zetelverdeling .tweedeKamer 20 [⟨950, 80⟩, ⟨50, 80⟩] = [19, 1] := by decide

/-- **In een kleine raad krijgt een lijst op gemiddelden hoogstens één zetel** (art. P 8 lid 3). De grote lijst haalt vier volle zetels en een restzetel op overschot, want de acht kleine halen de
75% niet. Van de vier zetels die dan over zijn, krijgt zij er één; de andere drie gaan naar kleine lijsten. -/
theorem art_P8_lid3_eenPerLijst : zetelverdeling .gemeenteraad 9 (⟨500, 80⟩ :: List.replicate 8 ⟨60, 80⟩) = [6, 1, 1, 1, 0, 0, 0, 0, 0] := by decide

/-- **Binnen een lijstengroep geldt geen drempel.** De tweede lijst krijgt een zetel met veertig stemmen, ver onder 75% van de groepskiesdeler van honderd. -/
theorem art_P12_geenDrempel : art_P12_P13_binnenGroep 3 [⟨230, 80⟩, ⟨40, 80⟩, ⟨30, 80⟩] = [2, 1, 0] := by decide

/-- Is er geen lijst meer die mee kan doen, dan valt er niets te loten; bij gelijke gemiddelden wel, bij ongelijke niet. -/
theorem lotNodig_alleenBijGelijk (o : Opgave) (t : Stand) : o.lotNodigOpGemiddelde t (fun _ => false) = false ∧
    (Opgave.lotNodigOpGemiddelde { lijsten := [⟨50, 80⟩, ⟨50, 80⟩], n := 1, stelsel := .gemiddelden false } { zetels := [0, 0] } fun _ => true) = true ∧
    (Opgave.lotNodigOpGemiddelde { lijsten := [⟨51, 80⟩, ⟨50, 80⟩], n := 1, stelsel := .gemiddelden false } { zetels := [0, 0] } fun _ => true) = false := by
  have h : o.kies (fun _ => false) = [] := by simp [Opgave.kies]
  refine ⟨by simp [Opgave.lotNodigOpGemiddelde, h, beste], by decide, by decide⟩

/-- Wie de kiesdeler haalt, kan in de Tweede Kamer wel een restzetel winnen: zesennegentig stemmen geven bij een kiesdeler van vijftig één volle zetel en de laatste restzetel. -/
theorem art_P7_lid2_bovenKiesdeler : zetelverdeling .tweedeKamer 20 [⟨904, 80⟩, ⟨96, 80⟩] = [18, 2] := by decide

/-- **Alleen een echte meerderheid krijgt een zetel cadeau** (art. P 9). Met veertig procent van de stemmen is een lijst de grootste, maar zij houdt gewoon acht van de negentien zetels. -/
theorem art_P9_geenMeerderheid : zetelverdeling .gemeenteraad 19 [⟨401, 80⟩, ⟨300, 80⟩, ⟨299, 80⟩] = [8, 6, 5] := by decide

/-- **Precies de helft is geen meerderheid.** Met de helft van de stemmen en zeven van de vijftien zetels blijft het daarbij; één stem meer en art. P 9 geeft er een achtste bij. -/
theorem art_P9_netDeHelft : let o := fun s => ({ lijsten := [⟨s, 80⟩, ⟨500, 80⟩], n := 15, stelsel := .overschotten true true } : Opgave)
    (o 500).art_P9_benadeeld { zetels := [7, 8] } = none ∧ (o 501).art_P9_benadeeld { zetels := [7, 8] } = some 0 ∧ (o 501).art_P9_benadeeld { zetels := [8, 7] } = none := by decide

end Wetgeving.Kieswet
