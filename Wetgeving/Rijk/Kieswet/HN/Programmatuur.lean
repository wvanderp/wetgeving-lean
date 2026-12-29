import Wetgeving.Rijk.Kieswet.HD.Registratie
import Wetgeving.Rijk.Kieswet.HE.Uitslagprogrammatuur
import Wetgeving.Rijk.Kieswet.HN.Stemopneming

/-!
# Kieswet, hoofdstuk Na, O, P en U: optellen met de programmatuur, controleren en openbaar maken

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). De regels gelden sinds 1 augustus 2025 (Stb. 2024, 92). Wie de
programmatuur moet gebruiken en wanneer het zonder gaat, staat in `HE/Uitslagprogrammatuur.lean`.

De weg van een stem: het stembureau telt met de hand, het gemeentelijk stembureau voert de aantallen in, het hoofdstembureau (als dat er is) en
het centraal stembureau tellen verder op. Papier gaat steeds voor op het digitale bestand (art. O 3).
-/

namespace Wetgeving.Kieswet

open Wetgeving.Kalender (maandenLater)

/-! ## Art. Na 26a, O 5a, O 16a, P 20a en U 3a: de invoer -/

/-- Eén keer invoeren. -/
@[artikel "Na 26a" 2, artikel "O 5a" 2, artikel "O 16a" 2, artikel "P 20a" 2, artikel "U 3a" 2]
structure Invoer where
  persoon : Nat
  /-- Lid van het bureau, of ondersteuner. -/
  bevoegd : Bool := true
  /-- Met de hand overgenomen van papier; zo niet, dan uit een digitaal bestand. -/
  handmatig : Bool := true
  aantallen : List Nat
  deriving DecidableEq, Repr

/-- Hoeveel van de twee keren met de hand moeten: beide bij het gemeentelijk stembureau, het nationaal briefstembureau en de Eerste Kamer; "ten
minste éénmaal" bij het hoofdstembureau en het centraal stembureau. Die twee krijgen ook een digitaal bestand van het bureau onder hen. -/
@[artikel "Na 26a" 2, artikel "O 5a" 2, artikel "O 16a" 2, artikel "P 20a" 2, artikel "U 3a" 2]
def Gebruiker.minstensHandmatig (orgaan : Vertegenwoordiging) : Gebruiker → Nat
  | .gemeentelijk | .nationaalBrief => 2
  | .hoofd => 1
  | .centraal => if orgaan == .eersteKamer then 2 else 1

/-- De invoer is goed gedaan: door twee verschillende bevoegde mensen, en vaak genoeg met de hand. -/
@[artikel "Na 26a" 2, artikel "O 5a" 2, artikel "O 16a" 2, artikel "P 20a" 2, artikel "U 3a" 2]
def art_Na26a_invoerGeldig (orgaan : Vertegenwoordiging) (g : Gebruiker) (a b : Invoer) : Bool :=
  a.persoon != b.persoon && a.bevoegd && b.bevoegd && decide (g.minstensHandmatig orgaan ≤ [a, b].countP (·.handmatig))

/-- **Niemand kan de uitslag in zijn eentje invoeren, en nergens gaat het zonder mensenwerk.** -/
theorem art_Na26a_tweeMensen (orgaan : Vertegenwoordiging) (g : Gebruiker) (a b : Invoer)
    (h : art_Na26a_invoerGeldig orgaan g a b = true) : a.persoon ≠ b.persoon ∧ (a.handmatig = true ∨ b.handmatig = true) := by
  simp only [art_Na26a_invoerGeldig, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  refine ⟨h.1.1.1, ?_⟩
  have h1 : 1 ≤ g.minstensHandmatig orgaan := by cases g <;> cases orgaan <;> decide
  cases ha : a.handmatig <;> cases hb : b.handmatig <;> simp_all <;> omega

/-- Een gemeentelijk stembureau mag geen bestand inlezen; een hoofdstembureau mag dat één van de twee keren. -/
theorem art_Na26a_bestandInlezen (a b : List Nat) (o : Vertegenwoordiging) :
    art_Na26a_invoerGeldig o .gemeentelijk ⟨1, true, true, a⟩ ⟨2, true, false, b⟩ = false ∧
      art_Na26a_invoerGeldig o .hoofd ⟨1, true, true, a⟩ ⟨2, true, false, b⟩ = true := by
  constructor <;> simp [art_Na26a_invoerGeldig, Gebruiker.minstensHandmatig]

/-- **De wet zegt niet dat de twee invoeren gelijk moeten zijn.** Wat er gebeurt als zij verschillen, laat zij aan het controleprotocol. -/
theorem art_Na26a_verschilNietGeregeld (o : Vertegenwoordiging) (g : Gebruiker) (a b : Invoer) (x y : List Nat) :
    art_Na26a_invoerGeldig o g { a with aantallen := x } { b with aantallen := y } = art_Na26a_invoerGeldig o g a b := rfl

/-- Art. Na 28 en O 18: uit welke registratie het aantal kiesgerechtigden komt dat het bureau overneemt. -/
@[artikel "Na 28", artikel "O 18"]
def art_Na28_registratie {G : Type} (gemeente : G) : Gebruiker → Option (Registratie G)
  | .gemeentelijk => some (.woongemeente gemeente)
  | .nationaalBrief => some .denHaag
  | _ => none

/-- Elke kiezer telt bij één bureau mee: wie in een gemeente woont daar, wie buiten Nederland woont bij het nationaal briefstembureau. -/
theorem art_Na28_elkeKiezerEenmaal {G : Type} (g : G) :
    art_Na28_registratie g .gemeentelijk = some (art_D1_D2_registratie (.gemeente g)) ∧
      art_Na28_registratie g .nationaalBrief = some (art_D1_D2_registratie (.elders : Woonplaats G)) := ⟨rfl, rfl⟩

/-! ## Art. Na 27, O 6, O 17 en P 20b: de controle -/

/-- Het oordeel van het bureau over de programmatuur, na het controleprotocol. -/
@[artikel "Na 27" 1, artikel "O 6" 1, artikel "O 17" 1, artikel "P 20b" 1]
structure Programmacontrole where
  betrouwbaar : Bool
  /-- Het gebrek kan na onderzoek worden hersteld. -/
  herstelbaar : Bool := true
  deriving DecidableEq, Repr

/-- De uitkomst van het programma blijft buiten beschouwing als het niet betrouwbaar werkte en dat niet te herstellen is. -/
@[artikel "Na 27" 1, artikel "O 6" 1, artikel "O 17" 1, artikel "P 20b" 1]
def Programmacontrole.buitenBeschouwing (c : Programmacontrole) : Bool := !c.betrouwbaar && !c.herstelbaar

/-- Welke uitkomst dan geldt: die van het programma, of die zonder. -/
@[artikel "Na 27" 1, artikel "O 6" 1, artikel "O 17" 1, artikel "P 20b" 1]
def Programmacontrole.uitkomst (c : Programmacontrole) (programma zonder : Telling) : Telling :=
  if c.buitenBeschouwing then zonder else programma

/-- **Een fout in het programma die te herstellen is, kost de programmatuur haar uitkomst niet**; alleen als er niets meer aan te doen is, telt
het bureau zonder. -/
theorem art_Na27_uitkomst (c : Programmacontrole) (p z : Telling) (h : p ≠ z) :
    c.uitkomst p z = z ↔ c.betrouwbaar = false ∧ c.herstelbaar = false := by
  cases hb : c.betrouwbaar <;> cases hh : c.herstelbaar <;> simp [Programmacontrole.uitkomst, Programmacontrole.buitenBeschouwing, hb, hh, h]

/-- Art. Na 27, O 6 en O 17 lid 1 en P 20b lid 1: wie de programmatuur onbetrouwbaar vindt, meldt dat aan de Kiesraad. Het centraal stembureau
doet dat bij raad, staten en waterschap; bij de andere verkiezingen is het zelf de Kiesraad. -/
@[artikel "Na 27" 1, artikel "O 6" 1, artikel "O 17" 1, artikel "P 20b" 1]
def Programmacontrole.meldenAanKiesraad (c : Programmacontrole) (orgaan : Vertegenwoordiging) (g : Gebruiker) : Bool :=
  c.buitenBeschouwing && !(g == .centraal && art_E15_centraalStembureau orgaan == .kiesraad)

/-- **De Kiesraad weet het altijd als een bureau het programma niet vertrouwt**: door een melding, of omdat hij het zelf is. Een fout die is
hersteld, hoeft niet te worden gemeld. -/
theorem art_Na27_kiesraadWeetHet (c : Programmacontrole) (orgaan : Vertegenwoordiging) (g : Gebruiker) :
    (c.buitenBeschouwing = true → c.meldenAanKiesraad orgaan g = true ∨ art_Ea6_voorziener orgaan g = .kiesraad) ∧
      (c.herstelbaar = true → c.meldenAanKiesraad orgaan g = false) := by
  constructor
  · intro h
    rw [art_Ea6_kiesraadAlleenZichzelf]
    simp only [Programmacontrole.meldenAanKiesraad, h, Bool.true_and]
    cases g <;> cases orgaan <;> decide
  · intro h; simp [Programmacontrole.meldenAanKiesraad, Programmacontrole.buitenBeschouwing, h]

/-- Art. Na 27 lid 3, O 6 lid 3, O 17 lid 3, P 1d lid 3 en P 20b lid 2: de Kiesraad maakt het controleprotocol uiterlijk op de dag van de
kandidaatstelling bekend. -/
@[artikel "Na 27" 3, artikel "O 6" 3, artikel "O 17" 3, artikel "P 1d" 3, artikel "P 20b" 2]
def art_Na27_lid3_protocolTijdig (bekend kandidaatstelling : Dag) : Bool := decide (bekend ≤ kandidaatstelling)

/-- Het samenwerkingsprotocol van art. Ea 8 moet er een dag eerder zijn dan het controleprotocol. -/
theorem art_Ea8_eerderDanControleprotocol (k : Dag) :
    art_Na27_lid3_protocolTijdig k k = true ∧ art_Ea8_lid4_tijdig k k = false ∧
      ∀ d, art_Ea8_lid4_tijdig d k = true → art_Na27_lid3_protocolTijdig d k = true := by
  refine ⟨decide_eq_true (Nat.le_refl k), decide_eq_false (Nat.lt_irrefl k), fun d h => ?_⟩
  exact decide_eq_true (Nat.le_of_lt (of_decide_eq_true h))

/-! ## Art. Na 32, Na 35, O 2, O 3, O 10 en P 1c: het bestand en het papier -/

/-- Waar een uitkomst heen gaat. -/
@[artikel "Na 32" 3, artikel "Na 35" 1]
inductive Ontvanger where
  | burgemeester | hoofdstembureau | centraalStembureau
  deriving DecidableEq, Repr

/-- Art. Na 32 lid 3: het gemeentelijk stembureau stuurt het digitale bestand naar de burgemeester, het centraal stembureau en, als dat er is, het
hoofdstembureau. -/
@[artikel "Na 32" 3]
def art_Na32_lid3_bestand (orgaan : Vertegenwoordiging) (kieskringen : Nat) : List Ontvanger :=
  .burgemeester :: (if art_E10_E11_hoofdstembureau orgaan kieskringen then [.hoofdstembureau] else []) ++ [.centraalStembureau]

/-- Art. Na 35 lid 1: het proces-verbaal zelf gaat naar het hoofdstembureau, en waar dat er niet is naar het centraal stembureau. -/
@[artikel "Na 35" 1]
def art_Na35_lid1_procesVerbaal (orgaan : Vertegenwoordiging) (kieskringen : Nat) : Ontvanger :=
  if art_E10_E11_hoofdstembureau orgaan kieskringen then .hoofdstembureau else .centraalStembureau

/-- **Wie het papier krijgt, heeft ook het bestand**, zodat het bureau ze kan vergelijken; en het centraal stembureau krijgt het bestand altijd
rechtstreeks. -/
theorem art_Na32_Na35_samen (orgaan : Vertegenwoordiging) (k : Nat) :
    art_Na35_lid1_procesVerbaal orgaan k ∈ art_Na32_lid3_bestand orgaan k ∧ .centraalStembureau ∈ art_Na32_lid3_bestand orgaan k := by
  unfold art_Na35_lid1_procesVerbaal art_Na32_lid3_bestand
  cases art_E10_E11_hoofdstembureau orgaan k <;> decide

/-- Hoe een proces-verbaal reist. -/
inductive Verzending where
  /-- "Overgebracht": het papier zelf. -/
  | papier
  | elektronisch
  deriving DecidableEq, Repr

/-- Art. Na 35 lid 1 en Ya 11: van het gemeentelijk stembureau naar het hoofdstembureau, bij de Tweede Kamer. Sint Eustatius en Saba sturen
elektronisch; `none` is een gemeente in Europees Nederland. -/
@[artikel "Na 35" 1, artikel "Ya 11"]
def art_Ya11_naarHoofdstembureau : Option Eiland → Verzending
  | some .sintEustatius | some .saba => .elektronisch
  | _ => .papier

/-- Art. O 10 lid 1 en Ya 12: van het hoofdstembureau naar het centraal stembureau. Uit kieskring 20 gaat het elektronisch. -/
@[artikel "O 10" 1, artikel "Ya 12"]
def art_Ya12_naarCentraalStembureau (kieskring : Nat) : Verzending := if kieskring == 20 then .elektronisch else .papier

/-- **Er vaart of vliegt geen proces-verbaal over zee.** Van Sint Eustatius en Saba naar het hoofdstembureau en van daar naar Den Haag gaat alles
elektronisch; op Bonaire, waar dat hoofdstembureau zit, gaat de eerste stap op papier. -/
theorem art_Ya11_Ya12_overzee :
    art_Ya11_naarHoofdstembureau (some .saba) = .elektronisch ∧ art_Ya11_naarHoofdstembureau (some .sintEustatius) = .elektronisch ∧
      art_Ya11_naarHoofdstembureau (some .bonaire) = .papier ∧
      art_Ya12_naarCentraalStembureau (art_E1_kieskring .openbaarLichaam) = .elektronisch ∧
      ∀ p g, art_Ya12_naarCentraalStembureau (art_E1_kieskring (.gemeente p g)) = .papier := by
  refine ⟨rfl, rfl, rfl, by decide, fun p g => ?_⟩
  have h := art_E1_lid2_kringInProvincie p g
  have h2 : art_E1_kieskring (.gemeente p g) ≠ 20 := by
    intro hx; rw [hx] at h; cases p <;> exact absurd h (by decide)
  simp [art_Ya12_naarCentraalStembureau, h2]

/-- Art. O 2 en P 1c: voldoet het bestand niet aan de eisen, dan vraagt het bureau het gemeentelijk stembureau om een nieuw. -/
@[artikel "O 2", artikel "P 1c"]
def art_O2_opnieuwVragen (ontvangen voldoetAanEisen : Bool) : Bool := !(ontvangen && voldoetAanEisen)

/-- Alleen een bestand dat er is en aan de eisen voldoet, is genoeg. -/
theorem art_O2_alleenGoedBestand (o v : Bool) : art_O2_opnieuwVragen o v = false ↔ o = true ∧ v = true := by cases o <;> cases v <;> decide

/-- Art. O 3: verschillen bestand en proces-verbaal, dan geldt het proces-verbaal. -/
@[artikel "O 3"]
def art_O3_geldend (_bestand procesVerbaal : Telling) : Telling := procesVerbaal

/-- Art. O 3: en dan vermeldt het hoofdstembureau dat in zijn proces-verbaal. -/
@[artikel "O 3"]
def art_O3_vermelden (bestand procesVerbaal : Telling) : Bool := bestand != procesVerbaal

/-- Art. P 1e lid 4 en P 1f lid 5: na een correctie wordt het bestand gelijk gemaakt aan het papier. -/
@[artikel "P 1e" 4, artikel "P 1f" 5]
def art_P1e_lid4_bestand (_oudBestand procesVerbaal : Telling) (corrigendum : Option Telling) : Telling :=
  art_Na14_geldend procesVerbaal corrigendum

/-- **Papier gaat voor, en het bestand volgt.** Wat er ook in het bestand stond: na een correctie geldt het corrigendum, het bestand zegt
hetzelfde, en er is geen verschil meer te vermelden. -/
theorem art_O3_P1e_papierGaatVoor (bestand pv : Telling) (c : Option Telling) :
    art_O3_geldend bestand (art_Na14_geldend pv c) = art_P1e_lid4_bestand bestand pv c ∧
      art_O3_vermelden (art_P1e_lid4_bestand bestand pv c) (art_Na14_geldend pv c) = false := by
  exact ⟨rfl, by simp [art_O3_vermelden, art_P1e_lid4_bestand]⟩

/-! ## Art. P 1b–P 1j: de controle door het centraal stembureau -/

/-- Art. P 1b: een melding is schriftelijk en onderbouwd, en komt 48 uur voor de zitting binnen. Zij mag sinds 2025 altijd ook over het digitale
bestand gaan (lid 2). De tijdstippen zijn in minuten. -/
@[artikel "P 1b" 1, artikel "P 1b" 2, artikel "P 1b" 3]
def art_P1b_behandelen (schriftelijk onderbouwd : Bool) (ontvangen zitting : Nat) : Bool :=
  schriftelijk && onderbouwd && art_P1b_lid3_opTijd ontvangen zitting

/-- **Wie te laat is met een fout in de telling, kan een fout in het programma nog melden.** Art. Ea 9 kent geen termijn. -/
theorem art_P1b_Ea9 (s o : Bool) (zitting : Nat) :
    art_P1b_behandelen s o zitting zitting = false ∧ art_Ea9_lid3_melding true true = true := by
  have : ¬ zitting + 48 * 60 ≤ zitting := by omega
  simp [art_P1b_behandelen, art_P1b_lid3_opTijd, art_Ea9_lid3_melding, this]

/-- De processen-verbaal die het centraal stembureau controleert. -/
@[artikel "P 1d" 1, artikel "P 1d" 2]
inductive TeControleren where
  | gemeentelijkStembureau | stembureau
  deriving DecidableEq, Repr

/-- Art. P 1d lid 1 en 2: die van de gemeentelijk stembureaus, en waar niet centraal is geteld ook die van de stembureaus. -/
@[artikel "P 1d" 1, artikel "P 1d" 2]
def art_P1d_controleert (centraleStemopneming : Bool) : List TeControleren :=
  .gemeentelijkStembureau :: if centraleStemopneming then [] else [.stembureau]

/-- **Ieder stembureau wordt nagekeken**: bij tellen in het stemlokaal kijkt het centraal stembureau zijn proces-verbaal na, bij centraal tellen
stelde het gemeentelijk stembureau de aantallen per kandidaat zelf vast. -/
theorem art_P1d_stembureaus (c : Bool) :
    .gemeentelijkStembureau ∈ art_P1d_controleert c ∧ (.stembureau ∈ art_P1d_controleert c ↔ c = false) := by cases c <;> decide

/-- Art. P 1e lid 1: bij een vermoeden van een fout draagt de voorzitter van het centraal stembureau het gemeentelijk stembureau op dat uit te
zoeken en zo nodig opnieuw te tellen. Sinds 2026 beslist de voorzitter, niet het hele bureau. -/
@[artikel "P 1e" 1, artikel "P 1i" 1]
def art_P1e_opdracht (orgaan : Vertegenwoordiging) (vermoedenFout : Bool) : Option CentraalStembureau :=
  if vermoedenFout then some (art_E15_centraalStembureau orgaan) else none

/-- **De Kiesraad kan een telling laten overdoen, maar alleen in één van zijn twee rollen.** Als centraal stembureau voor de Tweede Kamer kan hij een
nieuw onderzoek opdragen; als toezichthouder kan hij over dezelfde uitkomst geen procesaanwijzing geven (art. A 12). Bij een raadsverkiezing
heeft alleen het gemeentelijke centraal stembureau die bevoegdheid. -/
theorem art_P1e_tweeRollen :
    art_P1e_opdracht .tweedeKamer true = some .kiesraad ∧ art_P1e_opdracht .gemeenteraad true = some .gemeentelijk ∧
      (Aanwijzingsonderwerp.uitkomst (Gebruiker.gemeentelijk.vaststelling .tweedeKamer)).uitgesloten = true := by decide

/-- Art. P 1f lid 1: een correctie bij de gemeente leidt tot een corrigendum bij het hoofdstembureau, als dat er is. -/
@[artikel "P 1f" 1, artikel "P 1g" 1]
def art_P1f_corrigendumHoofdstembureau (orgaan : Vertegenwoordiging) (kieskringen : Nat) (corrigendumGemeente : Bool) : Bool :=
  corrigendumGemeente && art_E10_E11_hoofdstembureau orgaan kieskringen

/-- Bij raad en waterschap is er niets tussen gemeente en centraal stembureau dat moet worden verbeterd. -/
theorem art_P1f_nietBijRaad (k : Nat) (c : Bool) :
    art_P1f_corrigendumHoofdstembureau .gemeenteraad k c = false ∧ art_P1f_corrigendumHoofdstembureau .algemeenBestuur k c = false ∧
      art_P1f_corrigendumHoofdstembureau .tweedeKamer k c = c := by cases c <;> simp [art_P1f_corrigendumHoofdstembureau, art_E10_E11_hoofdstembureau]

/-- **De raadsverkiezing van 2026 na de stemming**: het gemeentelijk stembureau vergadert een dag later, de uitslag komt niet voor donderdag 26
maart. Een hoofdstembureau zou op de maandag daartussen vergaderen. Wie op dinsdag om tien uur een fout meldt, is op tijd voor een zitting op
donderdag om tien uur; een minuut later niet. -/
theorem raad2026_naStemming :
    (art_Na1_zitting .gemeenteraad).map (·.dag raad2026) = [Datum.nr ⟨2026, 3, 19⟩] ∧ art_O4_zitting.dag raad2026 = Datum.nr ⟨2026, 3, 23⟩ ∧
      (art_P20_lid1_vanaf .gemeenteraad).dag raad2026 = Datum.nr ⟨2026, 3, 26⟩ ∧
      art_P1b_behandelen true true (24 * 60 * 24 + uur 10) (24 * 60 * 26 + uur 10) = true ∧
      art_P1b_behandelen true true (24 * 60 * 24 + uur 10 1) (24 * 60 * 26 + uur 10) = false := by decide

/-! ## Art. O 11, P 23 en Ya 18: naar de Kiesraad -/

/-- Hoe de Kiesraad aan de uitslag komt. -/
@[artikel "O 11", artikel "P 23" 4, artikel "Ya 18"]
inductive Aanlevering where
  /-- Hij stelde de uitslag zelf vast. -/
  | eigenUitslag
  /-- Art. P 23 lid 4: het centraal stembureau stuurt haar. -/
  | centraalStembureau
  /-- Art. Ya 18: de gezaghebber stuurt haar, na de toelating van de gekozenen. -/
  | gezaghebber
  deriving DecidableEq, Repr

/-- Art. P 23 lid 4 en Ya 18: de aanlevering per orgaan. De kiescolleges volgen de regels voor provinciale staten (art. Pa 1 en Ya 22). -/
@[artikel "P 23" 4, artikel "Ya 18"]
def art_P23_lid4_aanlevering : Vertegenwoordiging → Aanlevering
  | .tweedeKamer | .eersteKamer | .europeesParlement => .eigenUitslag
  | .provincialeStaten | .algemeenBestuur | .gemeenteraad | .kiescollegeNietIngezetenen | .kiescollegeCaribisch => .centraalStembureau
  | .eilandsraad => .gezaghebber

/-- Art. O 11: bij provinciale staten met meer kieskringen komt ook de uitkomst per kieskring, van de burgemeester bij het hoofdstembureau. -/
@[artikel "O 11"]
def art_O11_perKieskring (orgaan : Vertegenwoordiging) (kieskringen : Nat) : Bool :=
  orgaan == .provincialeStaten && art_E10_E11_hoofdstembureau orgaan kieskringen

/-- **De Kiesraad kan de uitslagen van alle verkiezingen verzamelen** (art. A 3 lid 1 onder e): precies waar hij niet zelf centraal stembureau is,
stuurt een ander ze. Sinds 2025 ook die van de eilandsraden. -/
theorem art_A3_e_alleUitslagen (orgaan : Vertegenwoordiging) :
    art_P23_lid4_aanlevering orgaan = .eigenUitslag ↔ art_E15_centraalStembureau orgaan = .kiesraad := by cases orgaan <;> decide

/-- Een provincie met één kieskring heeft geen aparte uitkomst per kieskring. -/
theorem art_O11_eenKring : art_O11_perKieskring .provincialeStaten 1 = false ∧ art_O11_perKieskring .provincialeStaten 2 = true ∧
    art_O11_perKieskring .tweedeKamer 20 = false := by decide

/-! ## Art. I 18, N 31, Na 33, O 8, O 22, P 23 en T 11: elektronisch openbaar -/

/-- De processen-verbaal die zonder handtekening op internet komen, en of het digitale bestand erbij hoort. -/
@[artikel "I 18" 2, artikel "N 31" 2, artikel "Na 33" 1, artikel "O 8" 1, artikel "O 8" 2, artikel "O 22" 1, artikel "O 22" 2, artikel "P 23" 1,
  artikel "P 23" 3, artikel "T 11" 4]
def elektronischOpenbaar : List (String × Bool) :=
  [("I 18", false), ("N 31", false), ("Na 33", true), ("O 8", true), ("O 22", true), ("P 23", true), ("T 11", false)]

/-- Waar de gebruiker zijn uitkomst openbaar ziet worden. -/
@[artikel "Na 33" 1, artikel "O 8" 1, artikel "O 22" 1, artikel "P 23" 1]
def Gebruiker.openbaarmaking : Gebruiker → String
  | .gemeentelijk => "Na 33"
  | .hoofd => "O 8"
  | .nationaalBrief => "O 22"
  | .centraal => "P 23"

/-- **Ieder kan de optelling narekenen**: elk bureau dat de programmatuur gebruikt, ziet zijn proces-verbaal én zijn bestand openbaar worden. -/
theorem elektronischOpenbaar_elkeGebruiker (g : Gebruiker) : elektronischOpenbaar.contains (g.openbaarmaking, true) = true := by
  cases g <;> decide

/-- Art. N 31 lid 2, Na 33 lid 2, O 8 lid 3 en O 22 lid 3: zij blijven openbaar tot ten minste drie maanden na de beslissing over de toelating. -/
@[artikel "N 31" 2, artikel "Na 33" 2, artikel "O 8" 3, artikel "O 22" 3]
def art_Na33_lid2_openbaarTot (toelating : Dag) : Dag := maandenLater toelating 3

/-- Art. V 11a lid 1: het orgaan bewaart de stukken even lang en vernietigt ze daarna, behalve het proces-verbaal van het centraal
stembureau. -/
@[artikel "V 11a" 1]
def art_V11a_vernietigen (toelating : Dag) (vanCentraalStembureau : Bool) : Option Dag :=
  if vanCentraalStembureau then none else some (maandenLater toelating 3)

/-- **Zolang het papier er is, staat het ook op internet.** Na die drie maanden blijft alleen het proces-verbaal van het centraal stembureau
gegarandeerd bewaard. -/
theorem art_Na33_V11a_gelijkOp (d : Dag) :
    art_V11a_vernietigen d false = some (art_Na33_lid2_openbaarTot d) ∧ art_V11a_vernietigen d true = none := ⟨rfl, rfl⟩

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Onderaan de keten gaat alles met de hand, bovenaan de helft.** Alleen bij de Eerste Kamer voert ook het centraal stembureau beide keren met de hand in; het krijgt daar geen
digitaal bestand van een ander bureau. -/
theorem minstensHandmatig_perBureau (o : Vertegenwoordiging) : Gebruiker.gemeentelijk.minstensHandmatig o = 2 ∧ Gebruiker.nationaalBrief.minstensHandmatig o = 2 ∧
    Gebruiker.hoofd.minstensHandmatig o = 1 ∧ (Gebruiker.centraal.minstensHandmatig o = 2 ↔ o = .eersteKamer) := by cases o <;> decide

end Wetgeving.Kieswet
