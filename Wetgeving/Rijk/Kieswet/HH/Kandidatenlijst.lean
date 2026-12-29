import Wetgeving.Rijk.Kieswet.HC.Termijnen
import Wetgeving.Rijk.Kieswet.HP.Zetelverdeling
import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten

/-!
# Kieswet, hoofdstuk H en R: de inlevering van de kandidatenlijsten

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). Met art. Pa 9, Pa 10, Pa 14, Y 12, Ya 17, Ya 27 en Ya 28.
Het onderzoek van de lijsten staat in `HI/Onderzoek.lean`.
-/

namespace Wetgeving.Kieswet

/-! ## Art. H 4 lid 1: de ondersteuning -/

/-- Art. H 4 lid 1, Pa 10, Ya 27 en R 2 lid 1: het minimumaantal ondersteuningsverklaringen per kieskring (Eerste Kamer: per
provincie, van een statenlid). `zetels` is het aantal te verdelen zetels, `kring20` of het om kieskring Bonaire gaat. -/
@[artikel "H 4" 1, artikel "Pa 10", artikel "Ya 27", artikel "R 2" 1]
def art_H4_lid1_minimum (orgaan : Vertegenwoordiging) (zetels : Nat) (kring20 : Bool := false) : Nat :=
  match orgaan with
  | .tweedeKamer => if kring20 then 10 else 30
  | .gemeenteraad | .eilandsraad => if zetels < 19 then 10 else if zetels < 39 then 20 else 30
  | .kiescollegeNietIngezetenen | .kiescollegeCaribisch => 10
  | .eersteKamer => 1
  | .provincialeStaten | .algemeenBestuur | .europeesParlement => 30

/-- Een grotere raad vraagt nooit minder verklaringen. -/
theorem art_H4_lid1_monotoon (m n : Nat) (h : m ≤ n) :
    art_H4_lid1_minimum .gemeenteraad m ≤ art_H4_lid1_minimum .gemeenteraad n := by
  simp only [art_H4_lid1_minimum]; (repeat' split) <;> omega

/-- Een ondersteuningsverklaring (art. H 4 lid 1–5). -/
@[artikel "H 4"]
structure Ondersteuning where
  kiezer : Nat
  /-- Lid 1: vermeldt de kandidaten gelijk aan de lijst. -/
  gelijkAanLijst : Bool := true
  /-- Lid 2: de kiezer is in deze kieskring geregistreerd voor deze verkiezing. -/
  geregistreerdInKring : Bool := true
  /-- Lid 4: de aantekening van de burgemeester. -/
  aantekening : Bool := true
  /-- Lid 3: de dag van ondertekening. -/
  ondertekend : Dag
  deriving DecidableEq, Repr

/-- Art. I 2 lid 1 onder a: welke verklaringen meetellen. Wie er meer dan één tekende (lid 5), telt helemaal niet mee.
`alle` zijn alle verklaringen bij alle lijsten.

De termijn van lid 3 noemt art. I 2 niet als reden om niet mee te tellen; zij is hier dus geen eis. `art_H4_lid3_tijdig`
toetst haar apart. -/
@[artikel "I 2" 1, artikel "H 4" 5]
def art_I2_telt (alle : List Ondersteuning) (o : Ondersteuning) : Bool :=
  o.gelijkAanLijst && o.geregistreerdInKring && o.aantekening &&
    decide ((alle.filter (·.kiezer == o.kiezer)).length ≤ 1)

/-- Wie twee verklaringen tekent, steunt geen enkele lijst. -/
theorem art_I2_dubbelTeltNiet (o p : Ondersteuning) (rest : List Ondersteuning) (h : p.kiezer = o.kiezer) :
    art_I2_telt (o :: p :: rest) o = false := by
  simp [art_I2_telt, h]

/-- Hoe een aanduiding zich verhoudt tot de lijsten van de vorige verkiezing (art. H 4 lid 8). De getallen zijn de zetels die
toen aan elke betrokken lijst zijn toegekend. -/
@[artikel "H 4" 8]
inductive Voorgeschiedenis where
  /-- Eerste zin: dezelfde aanduiding. -/
  | zelfdeAanduiding (zetels : Nat)
  /-- Onder a: samenvoeging van aanduidingen. -/
  | samenvoeging (zetelsGezamenlijk : Nat) (zetelsPerGroepering : List Nat)
  /-- Onder b: een nieuwe naam voor groeperingen die apart meededen. -/
  | nieuweNaam (zetelsPerGroepering : List Nat)
  /-- Onder c: een nieuwe naam voor groeperingen die samen op één lijst stonden. -/
  | nieuweNaamNaSamenvoeging (zetels : Nat)
  /-- Een nieuwe groepering, of een lijst zonder aanduiding. -/
  | geen
  deriving DecidableEq, Repr

/-- Art. H 4 lid 8 en R 2 lid 5: geen ondersteuning nodig voor een groepering die al zetels had. Bij samenvoeging volstaat één
groepering met een zetel (onder a); bij een nieuwe naam moet ieder een zetel hebben (onder b). Dezelfde vrijstelling geldt voor
de waarborgsom (art. H 12–H 14 lid 2). -/
@[artikel "H 4" 8, artikel "R 2" 5, artikel "H 12" 2, artikel "H 13" 2, artikel "H 13a" 2, artikel "H 14" 2]
def art_H4_lid8_vrijgesteld : Voorgeschiedenis → Bool
  | .zelfdeAanduiding z | .nieuweNaamNaSamenvoeging z => decide (0 < z)
  | .samenvoeging z zs => decide (0 < z) || zs.any (0 < ·)
  | .nieuweNaam zs => decide (2 ≤ zs.length) && zs.all (0 < ·)
  | .geen => false

/-- Een nieuwe naam stelt strengere eisen dan een samengevoegde aanduiding van dezelfde groeperingen. -/
theorem art_H4_lid8_nieuweNaamStrenger (zs : List Nat) (h : art_H4_lid8_vrijgesteld (.nieuweNaam zs) = true) :
    art_H4_lid8_vrijgesteld (.samenvoeging 0 zs) = true := by
  cases zs with
  | nil => simp [art_H4_lid8_vrijgesteld] at h
  | cons z r =>
    simp [art_H4_lid8_vrijgesteld] at h ⊢
    exact .inl h.2.1

/-- Art. H 4: is er genoeg ondersteuning voor de lijst in deze kieskring? -/
@[artikel "H 4"]
def art_H4_voldoende (orgaan : Vertegenwoordiging) (zetels : Nat) (kring20 : Bool) (v : Voorgeschiedenis)
    (alle vanDezeLijst : List Ondersteuning) : Bool :=
  art_H4_lid8_vrijgesteld v ||
    decide (art_H4_lid1_minimum orgaan zetels kring20 ≤ (vanDezeLijst.filter (art_I2_telt alle)).length)

/-! ## Art. H 3, H 6 en H 9: de lijst -/

/-- Art. H 3 lid 1: de inleveraar is een kiezer voor deze verkiezing en toont een identiteitsbewijs. Bij het kiescollege voor
niet-ingezetenen kan ook een kiezer voor provinciale staten inleveren (art. Pa 9). -/
@[artikel "H 3" 1, artikel "Pa 9"]
def art_H3_lid1_inleveraar (orgaan : Vertegenwoordiging) (kiezer kiezerProvincialeStaten : Bool)
    (document : WetOpDeIdentificatieplicht.Document) : Bool :=
  (kiezer || (orgaan == .kiescollegeNietIngezetenen && kiezerProvincialeStaten)) &&
    WetOpDeIdentificatieplicht.art1_identiteitsbewijs document

/-- Art. H 6 lid 2 en R 4 lid 2: ten hoogste vijftig namen, of tachtig voor een groepering die meer dan vijftien zetels
kreeg. Bij samenvoeging telt één groepering met meer dan vijftien zetels, of de gezamenlijke lijst. -/
@[artikel "H 6" 2, artikel "R 4" 2]
def art_H6_lid2_maximum : Voorgeschiedenis → Nat
  | .zelfdeAanduiding z => if 15 < z then 80 else 50
  | .samenvoeging z zs => if 15 < z || zs.any (15 < ·) then 80 else 50
  | _ => 50

/-- Art. H 9 lid 3 en R 8 lid 3: zonder kopie van een identiteitsbewijs geldt de instemming van een kandidaat die nog geen
lid is, als ontbrekend. -/
@[artikel "H 9", artikel "R 8" 3]
def art_H9_instemming (verklaring zittendLid : Bool) (kopie : Option WetOpDeIdentificatieplicht.Document) : Bool :=
  verklaring && (zittendLid || kopie.any WetOpDeIdentificatieplicht.art1_identiteitsbewijs)

/-- Art. H 11 en R 10: een stel gelijkluidende lijsten: dezelfde kandidaten in dezelfde volgorde. -/
@[artikel "H 11" 1, artikel "R 10" 1]
def art_H11_lid1_gelijkluidend (a b : List Nat) : Bool := a == b

/-- Art. H 11 lid 2 en R 10 lid 2: een lijstengroep: dezelfde aanduiding of dezelfde eerste kandidaat. -/
@[artikel "H 11" 2, artikel "R 10" 2]
def art_H11_lid2_groep (aanduidingA aanduidingB : Option String) (a b : List Nat) : Bool :=
  (aanduidingA.isSome && aanduidingA == aanduidingB) || (a.head?.isSome && a.head? == b.head?)

/-- Een stel gelijkluidende lijsten is altijd ook een lijstengroep. -/
theorem art_H11_gelijkluidendIsGroep (x y : Option String) (a b : List Nat) (ha : a ≠ [])
    (h : art_H11_lid1_gelijkluidend a b = true) : art_H11_lid2_groep x y a b = true := by
  simp only [art_H11_lid1_gelijkluidend, beq_iff_eq] at h
  subst h
  cases a with
  | nil => exact absurd rfl ha
  | cons c r => simp [art_H11_lid2_groep]

/-- Art. H 10a lid 2 en 3 en R 9a lid 2 en 3: de gemachtigde mag alleen benoemingen sturen naar de volgorde die de groepering
vooraf vaststelde, en niet tegen een kandidaat die de voorkeurdrempel haalde. -/
@[artikel "H 10a", artikel "R 9a"]
def art_H10a_gebruikToegestaan (volgensVastgesteldeVolgorde voorEersteSamenkomst haaldeVoorkeurdrempel : Bool) :
    Bool :=
  volgensVastgesteldeVolgorde && !(voorEersteSamenkomst && haaldeVoorkeurdrempel)

/-! ## Art. H 12–H 14: de waarborgsom -/

/-- De waarborgsom per lijst of lijstengroep, in euro (of dollar): art. H 12, H 13, H 13a, H 14, Pa 14, Ya 17 en Ya 28. Hoofdstuk R
kent voor de Eerste Kamer geen waarborgsom. -/
@[artikel "H 12" 1, artikel "H 13" 1, artikel "H 13a" 1, artikel "H 14" 1, artikel "Pa 14", artikel "Ya 17",
  artikel "Ya 28"]
def art_H12_H14_waarborgsom : Vertegenwoordiging → Option Nat
  | .tweedeKamer | .europeesParlement => some 11250
  | .provincialeStaten => some 1125
  | .algemeenBestuur | .gemeenteraad | .kiescollegeNietIngezetenen | .eilandsraad | .kiescollegeCaribisch => some 225
  | .eersteKamer => none

/-- Art. H 12 lid 5 en H 13, H 13a en H 14 lid 5: de waarborgsom vervalt onder 75% van de kiesdeler. Behalve bij de Tweede
Kamer en het Europees Parlement mag de lijst dan ook geen zetel hebben gekregen. -/
@[artikel "H 12" 5, artikel "H 13" 5, artikel "H 13a" 5, artikel "H 14" 5]
def art_H12_lid5_vervalt (orgaan : Vertegenwoordiging) (V n stemcijfer zetels : Nat) : Bool :=
  !haaltDeel 3 4 V n stemcijfer &&
    (orgaan == .tweedeKamer || orgaan == .europeesParlement || zetels == 0)

/-- Wie de kiesdeler haalt, krijgt zijn geld altijd terug. Een lijst met een zetel in de Tweede Kamer of het Europees
Parlement raakt het dus nooit kwijt, want daar is de kiesdeler vereist (art. P 7 lid 2). -/
theorem art_H12_lid5_kiesdelerVeilig (orgaan : Vertegenwoordiging) (V n s z : Nat)
    (h : haaltDeel 1 1 V n s = true) : art_H12_lid5_vervalt orgaan V n s z = false := by
  simp [art_H12_lid5_vervalt, kiesdeler_haaltDrempel V n s h]

/-- In een raad van negentien of meer kan een lijst onder 75% een restzetel krijgen; dan blijft de waarborgsom behouden. -/
theorem art_H14_lid5_metRestzetel (V n s z : Nat) (hz : 0 < z) :
    art_H12_lid5_vervalt .gemeenteraad V n s z = false := by
  have : (z == 0) = false := by simp; omega
  simp [art_H12_lid5_vervalt, this]

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

open WetOpDeIdentificatieplicht (Document art1_identiteitsbewijs) in
/-- **Wie al in de raad zit, hoeft geen kopie van zijn paspoort bij te voegen**, een nieuwkomer wel. Zonder verklaring van instemming helpt geen van beide. -/
theorem art_H9_elkeEis (v z g : Bool) : art_H9_instemming v z (some (.identiteitskaart g)) = (v && (z || g)) ∧ art_H9_instemming v z none = (v && z) := by cases v <;> cases z <;> cases g <;> decide

/-- **Voor het kiescollege van niet-ingezetenen kan ook een kiezer voor de staten de lijst inleveren**, voor elk ander orgaan alleen een eigen kiezer. Een geldig document is altijd nodig. -/
theorem art_H3_wieLevertIn (o : Vertegenwoordiging) (k g : Bool) : (art_H3_lid1_inleveraar o false true (.identiteitskaart true) = true ↔ o = .kiescollegeNietIngezetenen) ∧
    art_H3_lid1_inleveraar o k false (.identiteitskaart g) = (k && g) := by cases o <;> cases k <;> cases g <;> decide

/-- Een partij met zestien zetels mag tachtig namen op de lijst zetten, een met vijftien vijftig. Bij een samenvoeging is één partij met zestien zetels genoeg. -/
theorem art_H6_zestien (z : Nat) (h : z ≤ 15) : art_H6_lid2_maximum (.zelfdeAanduiding 16) = 80 ∧ art_H6_lid2_maximum (.zelfdeAanduiding z) = 50 ∧
    art_H6_lid2_maximum (.samenvoeging z [z, 16]) = 80 ∧ art_H6_lid2_maximum (.samenvoeging 16 []) = 80 ∧ art_H6_lid2_maximum (.samenvoeging z [z, z]) = 50 ∧ art_H6_lid2_maximum .geen = 50 := by
  have h1 : ¬ 15 < z := by omega
  simp [art_H6_lid2_maximum, h1]

/-- **De partij kan met een gemachtigde de volgorde sturen, maar niet tegen de kiezer in.** Vóór de eerste samenkomst gaat een kandidaat met genoeg voorkeurstemmen voor. -/
theorem art_H10a_elkeEis (v s d : Bool) : art_H10a_gebruikToegestaan v s d = true ↔ v = true ∧ ¬ (s = true ∧ d = true) := by cases v <;> cases s <;> cases d <;> decide

/-- Twee lijsten horen bij elkaar door dezelfde naam erboven of dezelfde lijsttrekker. Twee lijsten zonder naam met een andere lijsttrekker niet, en een naam met een andere naam ook niet. -/
theorem art_H11_groep : art_H11_lid2_groep (some "A") (some "A") [1] [2] = true ∧ art_H11_lid2_groep none none [1, 2] [1, 3] = true ∧ art_H11_lid2_groep none none [1] [2] = false ∧
    art_H11_lid2_groep (some "A") (some "B") [1] [2] = false ∧ art_H11_lid2_groep none none [] [] = false := by decide

/-- Een verklaring telt als zij klopt met de lijst, van een kiezer uit de kring is, is afgetekend en de enige van die kiezer is. -/
theorem art_I2_elkeEis (g r a : Bool) (d : Dag) : let o : Ondersteuning := ⟨1, g, r, a, d⟩
    art_I2_telt [o, { o with kiezer := 2 }] o = true ↔ g = true ∧ r = true ∧ a = true := by cases g <;> cases r <;> cases a <;> simp [art_I2_telt]

/-- **Precies tien verklaringen is genoeg voor een raad van achttien zetels, negen niet.** Bij negentien zetels zijn het er twintig, bij negenendertig dertig. -/
theorem art_H4_preciesGenoeg : let v := fun n => (List.range n).map fun k => ({ kiezer := k, ondertekend := Datum.nr ⟨2026, 2, 2⟩ } : Ondersteuning)
    [(18, 10), (18, 9), (19, 20), (19, 19), (38, 20), (39, 30), (39, 29)].map (fun (z, n) => art_H4_voldoende .gemeenteraad z false .geen (v n) (v n)) =
      [true, false, true, false, true, true, false] := by decide

/-- **Eén zetel de vorige keer is genoeg voor vrijstelling.** Bij een samenvoeging volstaat één zetel van één partij, bij een nieuwe naam heeft elke partij er een nodig. -/
theorem art_H4_eenZetel : [Voorgeschiedenis.zelfdeAanduiding 1, .samenvoeging 1 [], .samenvoeging 0 [0, 1], .nieuweNaam [1, 1], .nieuweNaamNaSamenvoeging 1].all art_H4_lid8_vrijgesteld = true ∧
    [Voorgeschiedenis.zelfdeAanduiding 0, .samenvoeging 0 [0, 0], .nieuweNaam [1, 0], .nieuweNaam [1], .nieuweNaamNaSamenvoeging 0, .geen].any art_H4_lid8_vrijgesteld = false := by decide

end Wetgeving.Kieswet
