import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H07.Commissies
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H09.Klachtbehandeling
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H09.Ombudsman

/-!
# Wiv 2017, § 7.2.3: klachten (art. 114–124)

Bron: zie `H01/Begrippen.lean`.

Titel 9.2 Awb geldt niet (art. 114 lid 1), maar art. 115–124 nemen die titel voor een groot deel woordelijk over. Waar de
eisen gelijk zijn, rekent dit bestand daarom met de definities uit `AlgemeneWetBestuursrecht/H09/Ombudsman.lean`. Zo is te
zien waar de wetten uiteenlopen: bij de eis van een eerdere klacht (art. 121 onder h), bij het onderdeel dat hier ontbreekt
(9:23 onder m) en bij het bindende oordeel.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

open Wetgeving.Awb (Onbevoegdheidsfeiten GeenPlicht Verzoektermijn Onderzoeksplicht Ombudsverzoekschrift)

/-- Over wiens optreden kan worden geklaagd (art. 114 lid 1). -/
@[artikel "114" 1]
inductive Beklaagde where
  | betrokkenMinister | hoofdDienst | coordinator
  /-- Wie voor een dienst of de coördinator werkt. -/
  | medewerker
  | toetsingscommissie
  | ander
  deriving DecidableEq, Repr

/-- Art. 114 lid 1: staat de klacht open? Ieder kan klagen, ook over optreden jegens een ander of jegens een rechtspersoon. -/
@[artikel "114" 1]
def Beklaagde.klachtMogelijk (b : Beklaagde) (terUitvoeringVanWivOfWvo : Bool) : Bool :=
  terUitvoeringVanWivOfWvo && match b with
    | .toetsingscommissie | .ander => false
    | _ => true

/-- Over de toetsingscommissie kan een burger hier niet klagen. -/
theorem art114_toetsingscommissie (t : Bool) : Beklaagde.toetsingscommissie.klachtMogelijk t = false := by cases t <;> rfl

/-! ## Eerst naar de minister (art. 114 lid 3 en 121 onder h) -/

/-- Art. 114 lid 3: de klager stelde de minister in kennis en liet hem reageren, of dat was redelijkerwijs niet te vergen.
Anders dan art. 9:20 Awb is er geen uitzondering voor een klacht over de klachtbehandeling zelf. -/
@[artikel "114" 3]
def art114_lid3_voldaan (ministerKonReageren nietTeVergen : Bool) : Bool := ministerKonReageren || nietTeVergen

/-- Wie over de klachtbehandeling zelf klaagt, hoeft volgens de Awb niet eerst terug naar het bestuursorgaan; volgens de Wiv
wel naar de minister. -/
theorem art114_strengerDanAwb : Awb.art9_20_voldaan false false true = true ∧ art114_lid3_voldaan false false = false := by decide

/-- Art. 114 lid 4 (in afwijking van art. 9:12 lid 2 Awb): de kennisgeving van de minister wijst op de klachtafdeling, niet
op een ombudsman. -/
@[artikel "114" 4]
def art114_lid4_verwijzing (a : Awb.Klachtafhandeling) (klachtafdelingEnTermijn : Bool) : Bool :=
  { a with ombudsmanEnTermijn := klachtafdelingEnTermijn }.inOrde

/-- Een verwijzing naar de Nationale ombudsman maakt een kennisgeving niet goed. -/
theorem art114_lid4_nietOmbudsman (a : Awb.Klachtafhandeling) : art114_lid4_verwijzing a false = false := by
  simp [art114_lid4_verwijzing, Awb.Klachtafhandeling.inOrde]

/-- Art. 121 onder h: geen onderzoeksplicht als "niet is voldaan aan het vereiste van artikel 114, tweede lid". Welke
antwoorden op de vraag "is er een plicht?" kloppen met die tekst, als geen andere grond geldt? Lid 3 bevat een eis aan de
klager; dan volgt de plicht daaruit. Lid 2 legt de plicht zelf op, "tenzij artikel 120, 121 of 122 van toepassing is"; dan
volgt de plicht uit zichzelf. -/
@[artikel "114" 2, artikel "121"]
def art121_h_kloppend (verwijstNaarLid : Nat) (klagerVoldeedAanLid3 plicht : Bool) : Bool :=
  let vereisteVoldaan := if verwijstNaarLid = 3 then klagerVoldeedAanLid3 else plicht
  plicht == vereisteVoldaan

/-- **Art. 121 onder h draait in een kring.** Met de verwijzing die er staat, kloppen beide antwoorden; de tekst beslist dus
niets. Met een verwijzing naar lid 3 is er steeds precies één antwoord. Art. 9:23 onder h Awb verwijst op dezelfde plaats wel
naar die eis (art. 9:20 lid 1). -/
@[verkeerdeVerwijzing in "121" onder "h", staat "114" lid 2, bedoeld "114" lid 3]
theorem art121_h_kring (v p : Bool) : art121_h_kloppend 2 v p = true ∧ (art121_h_kloppend 3 v p = true ↔ p = v) := by
  cases v <;> cases p <;> decide

/-! ## Behandelen of niet (art. 119–123) -/

/-- Art. 121: de gronden zijn die van art. 9:23 Awb onder a tot en met l. Onderdeel m (een onafhankelijke klachtinstantie)
ontbreekt. Bij h lezen we art. 114 lid 3. -/
@[artikel "121"]
def art121_geldt (g : GeenPlicht) : Bool := g != .onafhankelijkeKlachtinstantie && g.geldt

/-- Art. 114 lid 2 met 120–122: wat de afdeling met de klacht moet. De onbevoegdheden van art. 120 zijn die van art. 9:22
Awb, de termijnen van art. 122 die van art. 9:24. -/
@[artikel "114" 2, artikel "114" 3, artikel "120", artikel "121", artikel "122" 1, artikel "122" 2]
def klachtplicht (f : Onbevoegdheidsfeiten) (g : List GeenPlicht) (ministerKonReageren : Bool) (t : Verzoektermijn)
    (ingediend : Dag) :
    Onderzoeksplicht :=
  if !f.bevoegd then .onbevoegd
  else if g.any art121_geldt || !art114_lid3_voldaan ministerKonReageren t.klachtNietTeVergen || t.teLaat ingediend then .vrij
  else .verplicht

/-- **De klachtafdeling moet nooit minder dan een ombudsman.** Zou een ombudsman bij dezelfde feiten moeten onderzoeken, dan
moet de klachtafdeling het ook, mits de minister eerst kon reageren. -/
theorem klachtplicht_minstensAwb (f : Onbevoegdheidsfeiten) (g : List GeenPlicht) (t : Verzoektermijn) (d : Dag)
    (h : Awb.onderzoeksplicht f g t d = .verplicht) : klachtplicht f g true t d = .verplicht := by
  unfold Awb.onderzoeksplicht at h
  split at h
  · contradiction
  · rename_i hb
    split at h
    · contradiction
    · rename_i hg
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hg
      have : g.any art121_geldt = false := by
        rw [List.any_eq_false] at hg ⊢
        intro x hx; have := hg.1 x hx; simp_all [art121_geldt]
      simp [klachtplicht, hb, this, hg.2, art114_lid3_voldaan]

/-- Het verschil is precies onderdeel m: behandelde een onafhankelijke instantie de klacht al, dan mag een ombudsman haar
laten liggen en de klachtafdeling niet. -/
theorem art121_verschilAwb (g : GeenPlicht) : art121_geldt g ≠ g.geldt ↔ g = .onafhankelijkeKlachtinstantie := by
  cases g with
  | bezwaarOpen n => cases n <;> decide
  | herhaling a b => cases a <;> cases b <;> decide
  | _ => decide

/-- Een jaar na de kennisgeving van de minister is de laatste dag. Wie op 9 februari 2023 bericht kreeg, kan nog op 9
februari 2024 klagen. -/
theorem art122_jaar :
    let t : Verzoektermijn := { klachtbehandelingGeeindigd := some (Datum.nr ⟨2023, 2, 9⟩), gedraging := Datum.nr ⟨2022, 6, 1⟩ }
    klachtplicht {} [] true t (Datum.nr ⟨2024, 2, 9⟩) = .verplicht ∧
      klachtplicht {} [] true t (Datum.nr ⟨2024, 2, 10⟩) = .vrij := by decide +kernel

/-- Art. 119 en 9:19 Awb: staat bezwaar, beroep of beklag open, dan gaat het klaagschrift door of terug; de dag van ontvangst
telt daar mee (art. 6:15 lid 3 Awb). -/
@[artikel "119" 1, artikel "119" 2]
def art119_doorzending (rechtsmiddelOpen wilTerug : Bool) (bijAfdeling bijInstantie : Dag) : Option (Awb.Overdracht × Dag) :=
  (Awb.art9_19_overdracht rechtsmiddelOpen wilTerug).map (·, Awb.art9_19_lid2_indieningsdag bijAfdeling bijInstantie false)

/-- Wie per ongeluk bij de klachtafdeling aanklopt, verliest zijn beroepstermijn niet. -/
theorem art119_termijn (a b : Dag) : art119_doorzending true false a b = some (.aanInstantie, a) := by
  simp [art119_doorzending, Awb.art9_19_overdracht, Awb.art9_19_lid2_indieningsdag, Awb.art6_15_lid3_dagVanIndiening]

/-- Art. 123: bericht als de afdeling niet onderzoekt of stopt. Dezelfde eis als art. 9:25 Awb, met de minister in de plaats
van het bestuursorgaan. -/
@[artikel "123" 1, artikel "123" 2]
def art123_bericht (liepAl klager minister beklaagde redenen : Bool) : Bool :=
  Awb.art9_25_voldaan liepAl klager minister beklaagde redenen

/-- Is het onderzoek al begonnen, dan is een brief aan de klager alleen niet genoeg. -/
theorem art123_ookMinister : art123_bericht true true false true true = false ∧
    art123_bericht false true false false true = true := by decide

/-! ## Behandeling (art. 115–118) -/

/-- Art. 115 lid 1–3: kan de afdeling de klacht wegens een gebrek laten liggen? Alleen na een kans op herstel. De eisen zijn
die van art. 9:28 Awb. -/
@[artikel "115" 1, artikel "115" 2, artikel "115" 3]
def art115_magAfzien (k : Ombudsverzoekschrift) (hersteltermijnGeboden hersteld : Bool) : Bool :=
  Awb.art9_28_lid3_magAfzien (!k.voldoet) hersteltermijnGeboden hersteld

/-- Een klacht kan niet anoniem, maar een vergeten naam is geen reden om haar meteen weg te leggen. -/
theorem art115_herstel (k : Ombudsverzoekschrift) (h : k.naamEnAdres = false) : art115_magAfzien k false false = false ∧
    art115_magAfzien k true false = true := by
  simp [art115_magAfzien, Awb.art9_28_lid3_magAfzien, Ombudsverzoekschrift.voldoet, h]

/-- Een lid van de klachtafdeling, voor één klacht (art. 116). -/
@[artikel "116"]
structure Klachtlid where
  voorzitter : Bool
  betrokkenBijOptreden : Bool
  deriving DecidableEq, Repr

/-- Art. 116 en 118 lid 1 (via art. 127 lid 1 ook voor meldingen): kan uit deze leden een kamer worden gevormd, de voorzitter
met twee andere leden, van wie niemand bij het optreden betrokken was? -/
@[artikel "116", artikel "118" 1, artikel "127" 1]
def kamerMogelijk (leden : List Klachtlid) : Bool :=
  let vrij := leden.filter (!·.betrokkenBijOptreden)
  vrij.any (·.voorzitter) && decide (2 ≤ (vrij.filter (!·.voorzitter)).length)

/-- **Met de kleinste wettige bezetting is er geen reserve.** Art. 98 lid 2 vraagt naast de voorzitter twee leden. Is één van
hen bij het optreden betrokken geweest, dan kan niemand de klacht behandelen: de wet kent voor deze afdeling geen
plaatsvervangers, voor de toetsingscommissie wel (art. 33 lid 1). -/
theorem klachtafdeling_zonderReserve (a b c : Bool) :
    kamerMogelijk [⟨true, a⟩, ⟨false, b⟩, ⟨false, c⟩] = true ↔ (a = false ∧ b = false ∧ c = false) := by
      cases a <;> cases b <;> cases c <;> decide

/-- Is de voorzitter betrokken, dan helpt ook een grotere afdeling niet. -/
theorem klachtafdeling_voorzitterBetrokken (leden : List Klachtlid) (h : ∀ l ∈ leden, l.voorzitter = true →
    l.betrokkenBijOptreden = true) :
    kamerMogelijk leden = false := by
  have : (leden.filter (!·.betrokkenBijOptreden)).any (·.voorzitter) = false := by
    rw [List.any_eq_false]
    intro l hl
    have ⟨h1, h2⟩ := List.mem_filter.mp hl
    intro hv
    simp [h l h1 hv] at h2
  simp only [kamerMogelijk, this, Bool.false_and]

/-- Art. 117 (via art. 130 ook voor meldingen) en 118 lid 2: gehoord zijn minister, beklaagde en klager; voor het verkeer
geldt hoofdstuk 2 Awb zonder de doorzendplicht van art. 2:3 lid 1. -/
@[artikel "117" 1, artikel "117" 2, artikel "118" 2, artikel "130"]
def klachtbehandelingInOrde (leden : List Klachtlid) (minister beklaagde klager : Bool) : Bool :=
  kamerMogelijk leden && Awb.art9_30_voldaan minister beklaagde klager

theorem art117_klagerGehoord (l : List Klachtlid) (m b k : Bool) (h : klachtbehandelingInOrde l m b k = true) :
    k = true ∧ Awb.art9_21_geldt true = false := by simp_all [klachtbehandelingInOrde, Awb.art9_30_voldaan, Awb.art9_21_geldt]

/-! ## Oordeel (art. 124) -/

/-- Wat de afdeling naast haar oordeel kan bepalen (art. 124 lid 4). -/
@[artikel "124" 4]
inductive Klachtmaatregel where
  | onderzoekStaken | bevoegdheidBeeindigen | gegevensVernietigen
  deriving DecidableEq, Repr

/-- Een oordeel over een klacht. -/
@[artikel "124"]
structure Klachtoordeel where
  /-- Lid 4: er was een onrechtmatige of onbehoorlijke gedraging. -/
  onrechtmatigOfOnbehoorlijk : Bool
  maatregelen : List Klachtmaatregel
  /-- Lid 4: de maatregelen houden verband met het optreden. -/
  verband : Bool
  /-- Lid 2: is er een uitspraak van een rechter, dan zijn de rechtsgronden daarvan in acht genomen. -/
  rechterlijkeUitspraak : Bool := false
  rechtsgrondenInAcht : Bool := false
  /-- Lid 3: met redenen meegedeeld aan de klager, voor zover de staatsveiligheid dat toelaat. -/
  redenenAanKlager : Bool
  staatsbelangVerzetZich : Bool := false
  deriving DecidableEq, Repr

/-- Art. 124 lid 1–4. De maatstaf en de band aan een rechterlijke uitspraak zijn die van art. 9:27 Awb. -/
@[artikel "124" 1, artikel "124" 2, artikel "124" 3, artikel "124" 4]
def Klachtoordeel.inOrde (k : Klachtoordeel) : Bool :=
  Awb.art9_27_oordeelInOrde true k.rechterlijkeUitspraak k.rechtsgrondenInAcht &&
    (k.maatregelen.isEmpty || (k.onrechtmatigOfOnbehoorlijk && k.verband)) &&
    (k.redenenAanKlager || k.staatsbelangVerzetZich)

/-- Art. 124 lid 5: voert de minister het oordeel uit, met bericht binnen twee weken aan de afdeling en de klager? -/
@[artikel "124" 5]
def Klachtoordeel.opgevolgd (k : Klachtoordeel) (uitgevoerd : List Klachtmaatregel) (ontvangen bericht : Dag) : Bool :=
  k.maatregelen.all (uitgevoerd.contains ·) && decide (bericht ≤ ontvangen + weken 2)

/-- **Hier bindt de klachtafdeling, waar een ombudsman alleen aanbeveelt.** Een bestuursorgaan kan een aanbeveling met een
goede motivering naast zich neerleggen; de minister kan dat met een bevel om gegevens te vernietigen niet. -/
theorem art124_bindend (k : Klachtoordeel) (o b : Dag) (h : .gegevensVernietigen ∈ k.maatregelen) :
    Awb.aanbevelingBeantwoord true true false true = true ∧ k.opgevolgd [] o b = false := by
  refine ⟨rfl, ?_⟩
  have : k.maatregelen.all (([] : List Klachtmaatregel).contains ·) = false := by
    rw [List.all_eq_false]; exact ⟨_, h, by simp⟩
  unfold Klachtoordeel.opgevolgd
  rw [this]; rfl

/-- Was er niets mis, dan kan de afdeling ook geen onderzoek laten staken. -/
theorem art124_lid4_alleenBijFout (k : Klachtoordeel) (h : k.inOrde = true) (hr : k.onrechtmatigOfOnbehoorlijk = false)
    : k.maatregelen = [] := by
  simp only [Klachtoordeel.inOrde, hr, Bool.false_and, Bool.or_false, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.1.2

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
