import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.AlcoholEnKansspelen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.OpenbareInrichtingen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.OpenbareOrde
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Termijnen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Werkdagen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Gemeenschappelijk
import Wetgeving.Gemeente.Nissewaard.VechtsportNissewaard.H01.Aanwijzing
import Wetgeving.Rijk.WetOpDeKansspelen.Titel1.Kansspel

/-!
# Hoofdstuk 2, afdeling 3 — Evenementen (2:24–2:26)

Brontekst: `bron/tekst/H2.md`, artikelen 2:24, 2:25 en 2:26.

Bewezen:
* de aanvraagtermijnen van 2:25 lid 5 en de weigeringsgrond van lid 7 zeggen hetzelfde;
* een tijdige aanvraag voor een B- of C-evenement geeft (zonder verlenging) altijd een beslissing
  uiterlijk op de dag van het evenement. Bij een A-evenement in een weekend kan de beslistermijn door
  de Algemene termijnenwet na het evenement aflopen;
* lid 7 maakt 1:8 lid 2 (drie weken) voor A/B/C-evenementen overbodig;
* een melding 10 werkdagen vooraf laat het verbod van lid 3 (binnen 5 dagen) altijd vóór het
  evenement vallen;
* 2:24 en 5:22 definiëren "evenement" en "snuffelmarkt" in termen van elkaar (circulair):
  er zijn twee consistente uitkomsten. `art2_24_isEvenement` kiest er een en
  `art2_24_lid1c_consistent` bewijst dat die keuze klopt.
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving.APVNissewaard2020
open Wetgeving
open Wetgeving.WetOpenbareManifestaties (Manifestatie)

/-! ## APV 2:24 Definities -/

/-- APV 2:24 lid 1 onder b: vermaak in een openbare inrichting. -/
@[artikel "2:24" 1]
structure Art2_24_InInrichting where
  ruimte : Art2_27_Ruimte
  /-- De vergunning van 2:28 heeft mede betrekking op deze verrichtingen. -/
  vergunningOmvatVermaak : Bool
  /-- Het vermaak is alleen in de besloten ruimte, dus niet op het terras. -/
  alleenInBeslotenRuimte : Bool
  deriving DecidableEq, Repr

/-- Onder b: beide voorwaarden na "mits" zijn vervuld en het is een openbare inrichting (2:27). -/
def Art2_24_InInrichting.uitgezonderd (i : Art2_24_InInrichting) : Bool :=
  art2_27_isOpenbareInrichting i.ruimte && i.vergunningOmvatVermaak && i.alleenInBeslotenRuimte

/-- De feiten van 2:38b over een speelgelegenheid, waar 2:39 over gaat. -/
@[artikel "2:24"]
structure Art2_24_Speelgelegenheid where
  publiekToegankelijk : Bool := true
  bedrijfsmatig : Bool := true
  spel : Bool := true
  /-- Er kan geld of iets inwisselbaars worden gewonnen of verloren. -/
  geldTeWinnenOfVerliezen : Bool := true
  deriving DecidableEq, Repr

/-- De exploitatie van een speelgelegenheid (2:39). -/
def Art2_24_Speelgelegenheid.is2_39 (s : Art2_24_Speelgelegenheid) : Prop :=
  art2_38b_lid1_speelgelegenheid s.publiekToegankelijk s.bedrijfsmatig s.spel
    s.geldTeWinnenOfVerliezen

instance (s : Art2_24_Speelgelegenheid) : Decidable s.is2_39 := by
  unfold Art2_24_Speelgelegenheid.is2_39 art2_38b_lid1_speelgelegenheid; infer_instance

/-- APV 2:24 lid 2 a–f: wat **mede** onder evenement valt. Het gaat om feiten; de APV omschrijft
"braderie", "straatfeest" en dergelijke niet. -/
@[artikel "2:24" 2]
inductive Art2_24_Mede where
  | herdenking
  | braderie
  /-- c: een optocht op deze plaats. -/
  | optocht (plaats : H1.Plaats)
  /-- d: een feest, muziekvoorstelling of wedstrijd op deze plaats. `aanDeWeg`: de plaats ligt aan
  de weg. -/
  | feestMuziekOfWedstrijd (plaats : H1.Plaats) (aanDeWeg : Bool)
  | straatfeestOfBuurtbarbecue
  /-- f: een wedstrijd of gala in deze vechtsport. -/
  | vechtsport (sport : VechtsportNissewaard.Vechtsport)
  deriving DecidableEq, Repr

/-- APV 2:24 lid 3: risicoklassen. -/
@[artikel "2:24" 3]
inductive Art2_24_Categorie where
  | nul | A | B | C
  deriving DecidableEq, Repr

/-- Een activiteit, beschreven met de feiten die 2:24 gebruikt. Of zij onder een andere regeling valt,
beslist die regeling. -/
@[artikel "2:24"]
structure Art2_24_Activiteit where
  /-- Een verrichting van vermaak (open norm). -/
  vermaak : Bool := true
  publiekToegankelijk : Bool := true
  /-- Lid 1 a: bioscoop- of theatervoorstelling of muzikaal optreden in een daarvoor bestemd gebouw. -/
  voorstellingInGebouw : Bool := false
  /-- Lid 1 b. -/
  inrichting : Option Art2_24_InInrichting := none
  /-- Lid 1 c: de markt, als het er een is. -/
  markt : Option H5.Markt := none
  /-- Lid 1 d: de gelegenheid tot spelen, voor de Wet op de kansspelen. -/
  kansspel : Option Wetgeving.WetOpDeKansspelen.Gelegenheid := none
  /-- Lid 1 e en lid 2 c: de manifestatie in de zin van de Wom. -/
  manifestatie : Option Manifestatie := none
  /-- Lid 1 f: een optreden als bedoeld in 2:9. -/
  optreden : Option Art2_9_Optreden := none
  /-- Lid 1 f: een speelgelegenheid als bedoeld in 2:39. -/
  speelgelegenheid : Option Art2_24_Speelgelegenheid := none
  /-- Lid 1 g. -/
  sportwedstrijd : Bool := false
  mede : Option Art2_24_Mede := none

/-- APV 2:24 lid 2 f: een categorie vechtsportwedstrijden of -gala's die de burgemeester heeft
aangewezen (Gemeenteblad 2023, 83132). -/
@[artikel "2:24" 2]
def art2_24_lid2f_aangewezen (op : Datum) (a : Art2_24_Activiteit) : Bool :=
  match a.mede with
  | some (.vechtsport v) => VechtsportNissewaard.art1_aangewezen v op
  | _ => false

/-- APV 2:24 lid 2: de activiteit is mede een evenement. Een optocht moet op de weg zijn en geen
betoging (Wom), een feest op of aan de weg. -/
@[artikel "2:24" 2]
def art2_24_lid2_mede (op : Datum)
    (a : Art2_24_Activiteit) : Bool :=
  match a.mede with
  | none => false
  | some (.optocht p) => decide (H1.art1_1_weg p) && a.manifestatie != some .betoging
  | some (.feestMuziekOfWedstrijd p aan) => decide (H1.art1_1_weg p) || aan
  | some (.vechtsport _) => art2_24_lid2f_aangewezen op a
  | some _ => true

/-- APV 2:24 lid 1 onder a, b en d–g: uitgezonderd volgens de regeling waar het onderdeel naar
verwijst. -/
@[artikel "2:24" 1]
def art2_24_lid1_uitgezonderdZonderC (op : Datum)
    (a : Art2_24_Activiteit) : Bool :=
  a.voorstellingInGebouw || a.inrichting.any (·.uitgezonderd) ||
    a.kansspel.any Wetgeving.WetOpDeKansspelen.art1_kansspel || a.manifestatie.isSome ||
    a.optreden.isSome || a.speelgelegenheid.any (fun s => decide s.is2_39) ||
    (a.sportwedstrijd && !art2_24_lid2f_aangewezen op a)

/-- APV 2:24 lid 1 onder c: een (jaar)markt van het college of een markt die voldoet aan de
omschrijving van 5:22, los van de vraag of het een evenement is. -/
@[artikel "2:24" 1]
def art2_24_lid1c_markt (a : Art2_24_Activiteit) : Bool :=
  a.markt.any fun m => m.opGemeentewetMarkt || m.snuffelmarktZonderLid2b

/-- APV 2:24 lid 1 a–g samen. -/
@[artikel "2:24" 1]
def art2_24_lid1_uitgezonderd (op : Datum)
    (a : Art2_24_Activiteit) : Bool :=
  art2_24_lid1_uitgezonderdZonderC op a || art2_24_lid1c_markt a

/-- APV 2:24, lezing "lid 2 gaat voor": wat onder lid 2 valt, is altijd een evenement. -/
@[artikel "2:24"]
def art2_24_isEvenement (op : Datum)
    (a : Art2_24_Activiteit) : Bool :=
  art2_24_lid2_mede op a ||
    (a.vermaak && a.publiekToegankelijk && !art2_24_lid1_uitgezonderd op a)

/-- APV 2:24, lezing "lid 1 gaat voor": een uitzondering uit lid 1 wint ook van lid 2. -/
@[artikel "2:24"]
def art2_24_isEvenement_lid1Voor (op : Datum)
    (a : Art2_24_Activiteit) : Bool :=
  !art2_24_lid1_uitgezonderd op a &&
    (art2_24_lid2_mede op a || (a.vermaak && a.publiekToegankelijk))

/-- Per onderdeel een geval waarin de regeling wel en een waarin zij niet geldt: bingo is een kansspel,
een schaaktoernooi om een prijs niet; vermaak in een café met passende vergunning is geen evenement,
op het terras wel; een betoging is geen evenement. -/
example :
    let ev := art2_24_isEvenement voorbeelddag
    let cafe : Art2_24_InInrichting := ⟨{ soort := .cafe }, true, true⟩
    ev {} = true ∧
    ev { kansspel := some ⟨true, true, false, true, true, false⟩ } = false ∧
    ev { kansspel := some ⟨true, false, true, true, true, false⟩ } = true ∧
    ev { inrichting := some cafe } = false ∧
    ev { inrichting := some { cafe with alleenInBeslotenRuimte := false } } = true ∧
    ev { manifestatie := some .betoging } = false ∧
    ev { optreden := some .straatartiest } = false ∧
    ev { speelgelegenheid := some {} } = false ∧
    ev { speelgelegenheid := some { geldTeWinnenOfVerliezen := false } } = true := by
  decide +kernel

/-- Voor voorbeelden: een straat, dus een weg in de zin van APV 1:1. -/
def voorbeeldStraat : H1.Plaats :=
  { openVoorPubliek := true
    wegvak := { onderdeel := some .wegOfPad, openVoorOpenbaarVerkeer := true } }

/-- Een intocht over straat is een evenement (lid 2 c), een protestmars niet. Een vechtsportgala is een
evenement als het geen sportwedstrijd is; een wedstrijd alleen als de burgemeester de categorie heeft
aangewezen: kooivechten sinds 25 februari 2023, boksen niet. -/
example :
    let gala (v : VechtsportNissewaard.Vechtsport) : Art2_24_Activiteit :=
      { sportwedstrijd := true, mede := some (.vechtsport v) }
    art2_24_isEvenement voorbeelddag { mede := some (.optocht voorbeeldStraat) } = true ∧
    art2_24_isEvenement voorbeelddag
      { mede := some (.optocht voorbeeldStraat), manifestatie := some .betoging } = false ∧
    art2_24_isEvenement voorbeelddag (gala .cageFight) = true ∧
    art2_24_isEvenement ⟨2023, 2, 24⟩ (gala .cageFight) = false ∧
    art2_24_isEvenement voorbeelddag (gala (.andere "boksen")) = false := by
  decide +kernel

/-- APV 2:24 leden 3 en 4: de risicoklasse berust op activiteit, publiek en ruimte,
volgens beleidsregels van de burgemeester. De beleidsregels leveren de classificatie. Beleidsregels met
de indeling zelf zijn niet gevonden; de Beleidsregels evenementenlocaties Spijkenisse (CVDR611288)
gaan over locaties. -/
@[artikel "2:24" 3]
def art2_24_lid3_risicoklasse {α β γ : Type} (beleid : α → β → γ → Art2_24_Categorie)
    (activiteit : α) (publiek : β) (ruimte : γ) : Art2_24_Categorie :=
  beleid activiteit publiek ruimte

/-- **Bevinding (interpretatie):** een sportwedstrijd op de weg valt onder lid 1 g
(uitgezonderd) én onder lid 2 d ("wedstrijd op of aan de weg", mede evenement). De twee
lezingen geven een verschillend antwoord. Wij kiezen "lid 2 gaat voor" (`art2_24_isEvenement`):
"mede" is de specifiekere regel. -/
theorem art2_24_lid1g_botst_met_lid2d :
    let a : Art2_24_Activiteit :=
      { sportwedstrijd := true, mede := some (.feestMuziekOfWedstrijd voorbeeldStraat false) }
    art2_24_isEvenement voorbeelddag a = true ∧
      art2_24_isEvenement_lid1Voor voorbeelddag a = false := by
  decide +kernel

/-- Zonder botsing tussen lid 1 en lid 2 zijn de twee lezingen gelijk. -/
theorem art2_24_lezingen_gelijk_zonder_botsing (op : Datum)
    (a : Art2_24_Activiteit)
    (h : art2_24_lid1_uitgezonderd op a = false ∨ art2_24_lid2_mede op a = false) :
    art2_24_isEvenement op a = art2_24_isEvenement_lid1Voor op a := by
  unfold art2_24_isEvenement art2_24_isEvenement_lid1Voor
  rcases h with h | h <;> rw [h] <;> simp [Bool.and_comm]

/-! ### Circulaire definitie met 5:22 (snuffelmarkt)

2:24 lid 1 c sluit "markten als bedoeld in … artikel 5:22" uit van evenement. Maar 5:22 lid 2 b
sluit "een evenement als bedoeld in artikel 2:24" uit van snuffelmarkt. Voor een activiteit die
aan beide basisomschrijvingen voldoet (publiek vermaak **en** een markt met tweedehands goederen
in een publiek gebouw) bepalen de twee definities elkaar niet: er zijn twee consistente
oplossingen. -/

/-- Een paar (is evenement, is snuffelmarkt) is consistent met 2:24 lid 1 c en 5:22 lid 2 b,
gegeven de basisomschrijvingen (`vermaak`: valt onder de hoofdregel van 2:24 lid 1;
`markt`: valt onder 5:22 lid 1). -/
@[artikel "2:24"]
def art2_24_consistentMet5_22 (vermaak markt : Bool) (ev snuf : Bool) : Bool :=
  (ev == (vermaak && !snuf)) && (snuf == (markt && !ev))

/-- **Bevinding:** de definities van evenement (2:24) en snuffelmarkt (5:22) zijn circulair.
Een "rommelmarkt-met-vermaak" kan consistent een evenement zijn (geen snuffelmarkt) of een
snuffelmarkt (geen evenement). -/
theorem art2_24_circulair_met_5_22 :
    art2_24_consistentMet5_22 true true true false = true ∧
    art2_24_consistentMet5_22 true true false true = true := by
  decide

/-- Is maar één van de basisomschrijvingen van toepassing, dan is de uitkomst wel uniek. -/
theorem art2_24_uniek_zonder_overlap (v m e s e' s' : Bool) (h : !(v && m))
    (h1 : art2_24_consistentMet5_22 v m e s) (h2 : art2_24_consistentMet5_22 v m e' s') :
    e = e' ∧ s = s' := by
  cases v <;> cases m <;> cases e <;> cases s <;> cases e' <;> cases s' <;> simp_all [art2_24_consistentMet5_22]

/-- APV 2:24 lid 1, met onder c de uitkomst van 5:22 zelf: `snuf` zegt of de markt een snuffelmarkt is. -/
@[artikel "2:24" 1]
def art2_24_isEvenementBij (snuf : Bool) (op : Datum)
    (a : Art2_24_Activiteit) : Bool :=
  art2_24_lid2_mede op a || (a.vermaak && a.publiekToegankelijk &&
    !(art2_24_lid1_uitgezonderdZonderC op a || a.markt.any (·.opGemeentewetMarkt) || snuf))

/-- De keuze van `art2_24_isEvenement` is consistent met 5:22 lid 2 b (`H5.art5_22_consistentMet2_24`). Vul de uitkomst in bij de markt
en laat 5:22 beslissen of het een snuffelmarkt is; dan geeft 2:24 weer dezelfde uitkomst. Bij overlap
is de markt dus een snuffelmarkt, tenzij lid 2 haar tot evenement maakt. -/
theorem art2_24_lid1c_consistent (op : Datum)
    (a : Art2_24_Activiteit) (m : H5.Markt) (hm : a.markt = some m) :
    art2_24_isEvenementBij
      (m.snuffelmarktZonderLid2b && !art2_24_isEvenement op a) op a =
      art2_24_isEvenement op a := by
  simp only [art2_24_isEvenementBij, art2_24_isEvenement, art2_24_lid1_uitgezonderd,
    art2_24_lid1c_markt, hm, Option.any_some, H5.Markt.snuffelmarktZonderLid2b,
    H5.Markt.opGemeentewetMarkt]
  cases art2_24_lid2_mede op a <;> cases art2_24_lid1_uitgezonderdZonderC op a <;>
    cases a.vermaak <;> cases a.publiekToegankelijk <;>
    cases m.collegemarkt.any H5.Collegemarkt.ingesteld <;> simp

/-- Een rommelmarkt in een sporthal is een snuffelmarkt en geen evenement. Staat er een overkapping
zonder wanden, dan is het geen snuffelmarkt en wel een evenement. Een braderie blijft een evenement. -/
example :
    let hal := H5.art5_22_voorbeeldSporthal
    art2_24_isEvenement voorbeelddag { markt := some hal } = false ∧
    art2_24_isEvenement voorbeelddag { markt := some { hal with
      bouwsel := { H1.voorbeeldSchuur with ruimte := ⟨true, true, false⟩ } } } = true ∧
    art2_24_isEvenement voorbeelddag { markt := some hal, mede := some .braderie } = true := by
  decide +kernel

/-! ## APV 2:25 Evenementen -/

/-- APV 2:25 lid 5 (en lid 6, lid 7): de termijn in weken per categorie. Categorie 0 heeft
geen vergunning en dus geen termijn. -/
@[artikel "2:25" 5]
def art2_25_termijnWeken : Art2_24_Categorie → Option Nat
  | .nul => none
  | .A => some 8
  | .B => some 13
  | .C => some 26

/-- APV 2:25 lid 5: de aanvraag (ontvangen op dag `ontvangen`) is tijdig voor een evenement
op dag `evenement`. -/
@[artikel "2:25" 5]
def art2_25_lid5_tijdig (c : Art2_24_Categorie) (ontvangen evenement : Dag) : Prop :=
  match art2_25_termijnWeken c with
  | some w => ontvangen + weken w ≤ evenement
  | none => True

/-- APV 2:25 lid 7: de weigeringsgrond "niet ten minste 8/13/26 weken voor aanvang
aangevraagd", hier apart uitgeschreven zoals in de tekst. -/
@[artikel "2:25" 7]
def art2_25_lid7_weigeringsgrond (c : Art2_24_Categorie) (ontvangen evenement : Dag) : Prop :=
  match c with
  | .A => ¬ (ontvangen + 7 * 8 ≤ evenement)
  | .B => ¬ (ontvangen + 7 * 13 ≤ evenement)
  | .C => ¬ (ontvangen + 7 * 26 ≤ evenement)
  | .nul => False

instance (c : Art2_24_Categorie) (o e : Dag) : Decidable (art2_25_lid5_tijdig c o e) := by
  unfold art2_25_lid5_tijdig; split <;> infer_instance
instance (c : Art2_24_Categorie) (o e : Dag) : Decidable (art2_25_lid7_weigeringsgrond c o e) := by
  unfold art2_25_lid7_weigeringsgrond; split <;> infer_instance

/-- Lid 5 en lid 7 zijn consistent: voor A/B/C mag precies geweigerd worden (lid 7) als de
aanvraag te laat is (lid 5). -/
theorem art2_25_lid7_iff_niet_lid5 (c : Art2_24_Categorie) (o e : Nat) (hc : c ≠ .nul) :
    art2_25_lid7_weigeringsgrond c o e ↔ ¬ art2_25_lid5_tijdig c o e := by
  cases c <;> simp_all [art2_25_lid7_weigeringsgrond, art2_25_lid5_tijdig, art2_25_termijnWeken,
    weken]

/-- APV 2:25 lid 6: de uiterste beslisdatum: de termijn na ontvangst, of een latere dag tot waar de
burgemeester de termijn heeft verlengd (`verlengdTot`). Art. 145 Gemeentewet verklaart de Algemene termijnenwet van toepassing. Die verlengt acht weken tot de eerste
werkdag, maar geldt niet voor dertien en zesentwintig weken (art. 4). -/
@[artikel "2:25" 6]
def art2_25_lid6_beslisdatum (c : Art2_24_Categorie) (ontvangen : Dag)
    (verlengdTot : Option Dag := none) : Option Dag :=
  ((art2_25_termijnWeken c).bind fun w => laatsteDag ontvangen (.weken w)).map fun d =>
    (verlengdTot.map (max d)).getD d

/-- Verlengen maakt de termijn nooit korter en kan tot elke latere dag: lid 6 noemt geen maximum. -/
theorem art2_25_lid6_verlenging (c : Art2_24_Categorie) (o v b : Nat)
    (hb : art2_25_lid6_beslisdatum c o = some b) :
    art2_25_lid6_beslisdatum c o (some v) = some (max b v) := by
  unfold art2_25_lid6_beslisdatum at hb ⊢
  obtain ⟨d, hd, he⟩ := Option.map_eq_some_iff.1 hb
  cases he
  rw [hd]; rfl

/-- Voor B- en C-evenementen gebruikt lid 6 precies de termijnen van lid 5. Bij een tijdige aanvraag
valt de beslissing (zonder verlenging) uiterlijk op de dag van het evenement. -/
theorem art2_25_lid6_beslissing_tijdig (c : Art2_24_Categorie) (hc : c = .B ∨ c = .C) (o e b : Nat)
    (ht : art2_25_lid5_tijdig c o e) (hb : art2_25_lid6_beslisdatum c o = some b) : b ≤ e := by
  rcases hc with rfl | rfl <;> cases hb <;> exact ht

/-- **Bevinding:** bij een A-evenement op een zondag kan de beslistermijn pas de maandag erna aflopen,
ook als de aanvraag op tijd was. Aanvraag op 17 december 2023, evenement op zondag 11 februari 2024,
beslissing uiterlijk maandag 12 februari. -/
theorem art2_25_lid6_A_naEvenement :
    let o : Dag := (⟨2023, 12, 17⟩ : Datum).nr
    let e : Dag := (⟨2024, 2, 11⟩ : Datum).nr
    art2_25_lid5_tijdig .A o e ∧ art2_25_lid6_beslisdatum .A o = some (e + 1) := by
  decide +kernel

/-- Lid 7 maakt de tijdsvoorwaarde van 1:8 lid 2 (minder dan drie weken vooraf) voor
A/B/C-evenementen overbodig: wie binnen drie weken aanvraagt, is ook te laat volgens lid 7,
en dan is geen oordeel over "behoorlijke behandeling" meer nodig. -/
theorem art2_25_lid7_omvat_1_8_lid2 (c : Art2_24_Categorie) (o e : Nat) (hc : c ≠ .nul)
    (h : o + weken 3 > e) : art2_25_lid7_weigeringsgrond c o e := by
  cases c <;> simp_all [art2_25_lid7_weigeringsgrond, weken] <;> omega

/-- APV 2:25 lid 2: de feiten voor de vrijstelling van een Categorie 0-evenement. -/
@[artikel "2:25" 2]
structure Art2_25_Cat0 where
  /-- a: aantal aanwezigen. -/
  aanwezigen : Nat
  begin : Moment
  eind : Moment
  /-- c. -/
  muziek : Bool := false
  /-- d: op de rijbaan, het (brom)fietspad of een parkeerplaats. -/
  opRijbaanPadOfParkeerplaats : Bool := false
  /-- d: anderszins een belemmering voor het verkeer en de hulpdiensten (open norm). -/
  belemmering : Bool := false
  /-- e: oppervlakte van elk geplaatst object, in dm² (25 m² = 2500 dm²). -/
  objecten : List Nat := []
  /-- f. -/
  organisator : Bool := true
  /-- g: de dag van de melding aan de burgemeester (`none`: geen melding). -/
  melding : Option Dag

/-- APV 2:25 lid 2 b: "tussen 11:00 uur en 23:00 uur plaatsvindt" — het hele evenement ligt
op één dag in `[11:00, 23:00]`. -/
@[artikel "2:25" 2]
def art2_25_lid2b_binnenTijden (begin eind : Moment) : Bool :=
  begin.dag == eind.dag && hm 11 0 ≤ begin.minuut && begin.minuut ≤ eind.minuut &&
    eind.minuut ≤ hm 23 0

/-- APV 2:25 lid 2: geen vergunning nodig voor een Categorie 0-evenement als aan **alle**
voorwaarden a–g is voldaan. De tien werkdagen telt `Werkdagen.lean`. -/
@[artikel "2:25" 2]
def art2_25_lid2_vrijgesteld (c : Art2_24_Categorie) (e : Art2_25_Cat0) : Bool :=
  c == .nul &&
  e.aanwezigen ≤ 150 &&
  art2_25_lid2b_binnenTijden e.begin e.eind &&
  !e.muziek && !e.opRijbaanPadOfParkeerplaats && !e.belemmering &&
  e.objecten.all (· < 2500) &&
  e.organisator &&
  meldingVooraf 10 e.begin.dag e.melding

/-- APV 2:25 lid 1: een evenement organiseren zonder vergunning (en zonder vrijstelling). -/
@[artikel "2:25" 1]
def art2_25_lid1_verboden (c : Art2_24_Categorie) (e : Art2_25_Cat0) (vergunning : Bool) : Prop :=
  overtreding True (vergunning ∨ art2_25_lid2_vrijgesteld c e)

/-- APV 2:25 lid 3: de laatste dag waarop het verbod op een gemeld Categorie 0-evenement kan vallen:
binnen 5 dagen na ontvangst van de melding, met de verlenging van de Algemene termijnenwet (art. 145
Gemeentewet). -/
@[artikel "2:25" 3]
def art2_25_lid3_uitersteVerbodsdag (meldingOntvangen : Dag) : Dag :=
  Wetgeving.AlgemeneTermijnenwet.art1_2_einddag Wetgeving.AlgemeneTermijnenwet.teltMee 5 (meldingOntvangen + 1)
    (meldingOntvangen + 5)

/-- Dit is de einddag volgens de Algemene termijnenwet. -/
theorem art2_25_lid3_volgtAtw (m : Nat) :
    Wetgeving.AlgemeneTermijnenwet.einddag m (.dagen 5) = some (art2_25_lid3_uitersteVerbodsdag m) := by
  simp only [Wetgeving.AlgemeneTermijnenwet.einddag, Wetgeving.AlgemeneTermijnenwet.nominaleEinddag,
    Option.map_some, art2_25_lid3_uitersteVerbodsdag]
  rw [ite_eq_right (by decide), show m + 5 - m = 5 from Nat.add_sub_cancel_left m 5]

/-- APV 2:25 lid 3: tijdvak en grond voor het gemeentelijke verbodsbesluit. -/
@[artikel "2:25" 3]
def art2_25_lid3_kanVerbieden (c : Art2_24_Categorie) (ontvangst besluit : Dag)
    (vermoedenGevaarVoorOrdeVeiligheidGezondheidOfMilieu : Bool) : Prop :=
  c = .nul ∧ ontvangst ≤ besluit ∧ besluit ≤ art2_25_lid3_uitersteVerbodsdag ontvangst ∧
    vermoedenGevaarVoorOrdeVeiligheidGezondheidOfMilieu

instance (c : Art2_24_Categorie) (o b : Dag) (g : Bool) :
    Decidable (art2_25_lid3_kanVerbieden c o b g) := by
  unfold art2_25_lid3_kanVerbieden; infer_instance

/-- **Na een melding op maandag kan het verbod vallen van die maandag tot en met maandag erop**: vijf dagen eindigen op zaterdag, en dan
loopt de termijn door. Zonder vermoeden van gevaar kan het nooit. -/
theorem art2_25_lid3_vijfDagen :
    let ma := (⟨2024, 2, 5⟩ : Datum).nr
    ¬ art2_25_lid3_kanVerbieden .nul ma (ma - 1) true ∧ art2_25_lid3_kanVerbieden .nul ma ma true ∧
    art2_25_lid3_kanVerbieden .nul ma (ma + 7) true ∧ ¬ art2_25_lid3_kanVerbieden .nul ma (ma + 8) true ∧
    ¬ art2_25_lid3_kanVerbieden .nul ma ma false := by
  decide +kernel

/-- Een besluit van de burgemeester om een Categorie 0-evenement te verbieden (lid 3). -/
@[artikel "2:25"]
structure Art2_25_Verbodsbesluit where
  dag : Dag
  /-- Er is aanleiding te vermoeden dat de openbare orde, de openbare veiligheid, de volksgezondheid of
  het milieu in gevaar komt (een oordeel van de burgemeester). -/
  vermoedenGevaar : Bool
  deriving DecidableEq, Repr

/-- APV 2:25 lid 3: het evenement is verboden: het besluit viel op tijd na de melding en heeft een van
de genoemde gronden. -/
@[artikel "2:25" 3]
def art2_25_lid3_verboden (c : Art2_24_Categorie) (e : Art2_25_Cat0)
    (besluit : Option Art2_25_Verbodsbesluit) : Prop :=
  match e.melding, besluit with
  | some m, some b => art2_25_lid3_kanVerbieden c m b.dag b.vermoedenGevaar
  | _, _ => False

instance (c : Art2_24_Categorie) (e : Art2_25_Cat0) (b : Option Art2_25_Verbodsbesluit) :
    Decidable (art2_25_lid3_verboden c e b) := by
  unfold art2_25_lid3_verboden; split <;> infer_instance

/-- APV 2:25 leden 1–3: voor een evenement geldt een vergunningplicht en kan
een verbodsbesluit volgens lid 3 een gemeld categorie 0-evenement verhinderen. -/
@[artikel "2:25"]
def art2_25_verboden (a : Art2_24_Activiteit)
    (c : Art2_24_Categorie) (e : Art2_25_Cat0) (organiseert passendeVergunning : Bool)
    (verbod : Option Art2_25_Verbodsbesluit := none) : Prop :=
  art2_24_isEvenement e.begin.datum a ∧ organiseert ∧
    (art2_25_lid1_verboden c e passendeVergunning ∨ art2_25_lid3_verboden c e verbod)

instance (a : Art2_24_Activiteit) (c : Art2_24_Categorie)
    (e : Art2_25_Cat0) (o p : Bool) (b : Option Art2_25_Verbodsbesluit) :
    Decidable (art2_25_verboden a c e o p b) := by
  unfold art2_25_verboden art2_25_lid1_verboden overtreding; infer_instance

/-- Een buurtbarbecue met 150 gasten op zaterdag 6 april 2024 van 12.00 tot 22.00 uur, zonder muziek. -/
@[artikel "2:25"]
def art2_25_barbecue : Art2_25_Cat0 :=
  { aanwezigen := 150, begin := .op ⟨2024, 4, 6⟩ 12 0, eind := .op ⟨2024, 4, 6⟩ 22 0
    melding := some (⟨2024, 3, 21⟩ : Datum).nr }

/-- Gemeld op donderdag 21 maart is precies tien werkdagen vooraf: Goede Vrijdag en tweede paasdag
tellen niet mee. Een dag later is te laat. Met 151 gasten, met muziek of zonder melding geldt de
vrijstelling niet. -/
example :
    art2_25_lid2_vrijgesteld .nul art2_25_barbecue = true ∧
    art2_25_lid2_vrijgesteld .nul
      { art2_25_barbecue with melding := some (⟨2024, 3, 22⟩ : Datum).nr } = false ∧
    art2_25_lid2_vrijgesteld .nul { art2_25_barbecue with aanwezigen := 151 } = false ∧
    art2_25_lid2_vrijgesteld .nul { art2_25_barbecue with muziek := true } = false ∧
    art2_25_lid2_vrijgesteld .nul { art2_25_barbecue with melding := none } = false := by
  decide +kernel

/-- De barbecue is gemeld op 21 maart. Een verbod op dinsdag 26 maart is op tijd, een verbod op
woensdag 27 maart niet, en een verbod zonder grond telt niet. -/
example :
    let bbq (b : Option Art2_25_Verbodsbesluit) := art2_25_verboden
      { mede := some .straatfeestOfBuurtbarbecue } .nul art2_25_barbecue true false b
    ¬ bbq none ∧ bbq (some ⟨(⟨2024, 3, 26⟩ : Datum).nr, true⟩) ∧
    ¬ bbq (some ⟨(⟨2024, 3, 27⟩ : Datum).nr, true⟩) ∧
    ¬ bbq (some ⟨(⟨2024, 3, 26⟩ : Datum).nr, false⟩) := by
  decide +kernel

/-- Een A-evenement is nooit vrijgesteld (lid 2 geldt alleen voor categorie 0). -/
theorem art2_25_lid2_alleen_cat0 (c : Art2_24_Categorie) (e : Art2_25_Cat0)
    (h : art2_25_lid2_vrijgesteld c e = true) : c = .nul := by
  simp only [art2_25_lid2_vrijgesteld, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1

/-- APV 2:25 lid 4: voor categorie A, B en C is het vastgestelde formulier vereist. -/
@[artikel "2:25" 4]
def art2_25_lid4_nageleefd (c : Art2_24_Categorie)
    (schriftelijk elektronisch vastgesteldFormulier : Prop) : Prop :=
  c ≠ .nul → (schriftelijk ∨ elektronisch) ∧ vastgesteldFormulier

/-- APV 2:25 lid 9: geen positieve fictieve beschikking. -/
@[artikel "2:25" 9]
def art2_25_lid9_lexSilentioPositivo : Wetgeving.Dienstenwet.Regeling := .nietVanToepassing

/-- Zoeken naar de eerste meetellende dag gaat niet voorbij een meetellende dag. -/
theorem eersteVanaf_le (telt : Dag → Bool) (n : Nat) (d x : Nat) (h : d ≤ x) (hx : telt x = true) :
    Wetgeving.AlgemeneTermijnenwet.eersteVanaf telt n d ≤ x := by
  refine Nat.not_lt.1 fun hl => ?_
  have := (Wetgeving.AlgemeneTermijnenwet.eersteVanaf_grens telt n d).2 x h hl
  rw [hx] at this; cases this

/-- De voorlaatste stap van `werkdagenVooraf`: de vorige werkdag telt mee en ligt eerder. -/
theorem werkdagenVooraf_stap (n d e : Nat) (h : werkdagenVooraf d (n + 1) = some e) :
    ∃ f : Nat, f < d ∧ Wetgeving.AlgemeneTermijnenwet.teltMee f = true ∧ werkdagenVooraf f n = some e := by
  unfold werkdagenVooraf at h
  obtain ⟨f, hf, he⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨f, vorigeWerkdag_eerder d f hf, List.find?_some hf, he⟩

/-- Lid 2 g en lid 3 passen bij elkaar: wordt 10 werkdagen vooraf gemeld (lid 2 g), dan valt
de uiterste dag voor een verbod (lid 3) altijd vóór de dag van het evenement, ook met feestdagen en
de verlenging van de Algemene termijnenwet. -/
theorem art2_25_lid3_verbod_voor_evenement (evenement melding : Nat)
    (h : meldingVooraf 10 evenement (some melding) = true) :
    art2_25_lid3_uitersteVerbodsdag melding < evenement := by
  unfold meldingVooraf at h
  split at h
  · rename_i m grens hm hg
    cases hm
    have hmg : melding ≤ grens := of_decide_eq_true h
    obtain ⟨f1, h1, t1, g1⟩ := werkdagenVooraf_stap 9 _ _ hg
    obtain ⟨f2, h2, t2, g2⟩ := werkdagenVooraf_stap 8 _ _ g1
    obtain ⟨f3, h3, t3, g3⟩ := werkdagenVooraf_stap 7 _ _ g2
    have k3 := werkdagenVooraf_le 7 f3 grens g3
    have k1 := werkdagenVooraf_le 9 f1 grens g1
    refine Nat.lt_of_le_of_lt ?_ h1
    unfold art2_25_lid3_uitersteVerbodsdag Wetgeving.AlgemeneTermijnenwet.art1_2_einddag
    simp only [show (3 : Nat) ≤ 5 from by decide, ite_true]
    refine eersteVanaf_le _ _ _ _ (Nat.max_le.2 ⟨?_, ?_⟩) t1
    · exact Nat.le_trans (Nat.add_le_add hmg (by decide : 5 ≤ 9)) k1
    · refine Nat.le_trans (eersteVanaf_le _ _ _ f2 (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ?_ h3)) t2)
        (Nat.le_of_lt h2)
      exact eersteVanaf_le _ _ _ f3
        (Nat.le_trans (Nat.add_le_add hmg (by decide : 1 ≤ 7)) k3) t3
  · cases h

/-- APV 2:25 lid 8: aanvullende weigeringsgrond voor vechtsportevenementen (2:24 lid 2 f). "In enig
opzicht van slecht levensgedrag" is een oordeel van de burgemeester. -/
@[artikel "2:25" 8]
def art2_25_lid8_weigeringsgrond (op : Datum)
    (a : Art2_24_Activiteit) (slechtLevensgedrag : Bool) : Bool :=
  art2_24_lid2f_aangewezen op a && slechtLevensgedrag

/-! ## APV 2:26 Ordeverstoring -/

/-- APV 2:26: de orde verstoren bij een evenement. "De orde verstoren" is een open norm. -/
@[artikel "2:26"]
def art2_26_verboden (op : Datum) (a : Art2_24_Activiteit) (ordeVerstoord : Prop) : Prop :=
  art2_24_isEvenement op a = true ∧ ordeVerstoord

end Wetgeving.APVNissewaard2020.H2
