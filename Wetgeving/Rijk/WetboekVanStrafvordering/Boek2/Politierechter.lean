import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Uitspraak
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Terechtzitting

/-!
# Wetboek van Strafvordering, Boek 2, titel VII: de politierechter (art. 367–381)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (jaar)

/-- Art. 367: de titels V en VI gelden ook hier, behalve waar titel VII afwijkt; de politierechter heeft de bevoegdheden van de voorzitter. -/
@[artikel "367"]
def art367_geldt (titelVIIWijktAf : Bool) : Bool := !titelVIIWijktAf

/-- Art. 368: naar de politierechter? Een eenvoudige zaak met een eis van hoogstens een jaar gevangenisstraf (in dagen). -/
@[artikel "368"]
def art368_politierechter (eenvoudig : Bool) (eis : Nat) : Bool := eenvoudig && decide (eis ≤ jaar 1)

/-- Art. 369 lid 1: hoogstens een jaar gevangenisstraf. -/
@[artikel "369" 1]
def art369_magOpleggen (gevangenisstraf : Nat) : Bool := decide (gevangenisstraf ≤ jaar 1)

/-- Art. 369 lid 2: verwijzen naar de meervoudige kamer: als hij dat nodig vindt, en altijd als terbeschikkingstelling (art. 37a Sr) of plaatsing in een
inrichting voor stelselmatige daders (art. 38m Sr) in beeld komt. -/
@[artikel "369" 2]
def art369_verwijzen (meervoudigNodig tbsOfIsd : Bool) : Bool := meervoudigNodig || tbsOfIsd

/-- **De grens is de straf die wordt geëist of opgelegd, niet de straf die op het feit staat.** Een diefstal met geweld, met negen jaar bedreigd, kan
naar de politierechter als niet meer dan een jaar wordt geëist. -/
theorem art368_strafbedreigingTeltNiet (eis : Nat) (h : eis ≤ jaar 1) : art368_politierechter true eis = true ∧ art369_magOpleggen eis = true := by
  simp [art368_politierechter, art369_magOpleggen, h]

/-! ## Dagvaarding (art. 370–376) -/

/-- Art. 370 lid 1: ten minste drie dagen tussen betekening en zitting; art. 375: geen termijn bij voorgeleiding op dezelfde dag (supersnelrecht). -/
@[artikel "370" 1, artikel "375" 1]
def art370_opTijd (betekend zitting : Dag) (zelfdeDagVoorgeleid : Bool) : Bool := zelfdeDagVoorgeleid || decide (betekend + 3 < zitting)

/-- Art. 370 lid 2: het bezwaar tegen de dagvaarding moet bij een termijn onder de acht dagen vóór de zitting binnen zijn, anders geldt art. 262. -/
@[artikel "370" 2]
def art370_bezwaarTijdig (betekend zitting ingediend : Dag) : Bool :=
  if zitting < betekend + 9 then decide (ingediend < zitting) else decide (ingediend ≤ art262_bezwaarTot betekend)

/-- **Wie op de vierde dag terechtstaat, heeft drie dagen voor een bezwaarschrift in plaats van acht.** -/
theorem art370_korterBezwaar (b i : Nat) : art370_bezwaarTijdig b (b + 4) i = decide (i < b + 4) := by
  have h : (b + 4 : Nat) < b + 9 := by omega
  exact ite_eq_left h

/-- De verkorte dagvaarding na aanhouding (art. 370a). -/
@[artikel "370a" 1, artikel "370a" 2, artikel "370a" 3]
structure VerkorteDagvaarding where
  oproeping : Bool
  mededelingRechten : Bool
  aankondigingAanvulling : Bool
  /-- Aantal dagen tussen toezending van de aanvulling en de zitting. -/
  aanvullingVooraf : Nat
  deriving DecidableEq, Repr

/-- Art. 370a: oproeping, mededelingen en de aanvulling ten minste drie dagen vooraf. Lid 2 onder b verwijst voor de rechten naar art. 260 lid 3, maar die
staan in lid 4; lid 3 gaat over de opgave van getuigen. -/
@[artikel "370a" 1, artikel "370a" 2, artikel "370a" 3]
def VerkorteDagvaarding.geldig (d : VerkorteDagvaarding) : Bool :=
  d.oproeping && d.mededelingRechten && d.aankondigingAanvulling && decide (3 ≤ d.aanvullingVooraf)

/-- Art. 371: wat de politierechter als raadkamer mag beslissen. -/
@[artikel "371"]
inductive Raadkamertaak371 where
  | uitstelArt262
  /-- De vordering van art. 68 lid 3. -/
  | hechtenisArt68
  | bezwaarDagvaarding
  | anders
  deriving DecidableEq, Repr

@[artikel "371"]
def Raadkamertaak371.politierechter (t : Raadkamertaak371) : Bool := t != .anders

/-- Art. 372: uitstel bij de eerste verschijning in het belang van de verdediging, als het verzoek gegrond voorkomt. -/
@[artikel "372", artikel "394"]
def art372_uitstel (eersteVerschijning gegrond : Bool) : Bool := eersteVerschijning && gegrond

/-- Art. 373 en 391: getuigen, deskundigen en tolken mogen mondeling worden opgeroepen, door de officier of aangewezen ambtenaren. -/
@[artikel "373", artikel "391"]
def art373_mondeling (doorOfficier doorAangewezene : Bool) : Bool := doorOfficier || doorAangewezene

/-- Art. 374 lid 1 en 398 onder 5°: volstaat de aantekening dat stukken zijn overgelegd? Tenzij de aanwezige verdachte of raadsman voorlezing vraagt. Zo'n
stuk telt ook tegen de verdachte. Bij verstek hoeft zelfs de aantekening niet (art. 374 lid 2). -/
@[artikel "374" 1, artikel "374" 2, artikel "398"]
def art374_zonderVoorlezing (voorlezingVerlangd : Bool) : Bool := !voorlezingVerlangd

/-- **Voor de politierechter moet de verdachte zelf om voorlezing vragen**; voor de meervoudige kamer telt een niet besproken stuk nooit tegen hem
(art. 301 lid 4). -/
theorem art374_afwijking : art374_zonderVoorlezing false = true ∧ Stukbehandeling.nietBesproken.tegenVerdachte = false := by decide

/-- Art. 375 lid 1–3: snelrecht bij heterdaad na voorgeleiding: dezelfde dag, met een korte aanduiding van het feit, zonder verdediging door een
gemachtigde advocaat (art. 279 geldt niet). Getuigen kunnen mondeling worden uitgenodigd. -/
@[artikel "375" 1, artikel "375" 2, artikel "375" 3]
def art375_zelfdeDag (aangehoudenArt53 voorgeleid : Bool) : Bool := aangehoudenArt53 && voorgeleid

/-- Art. 376: na een korte aanduiding volgt op de zitting een nadere opgave, mondeling en schriftelijk, die aan art. 261 lid 1 voldoet. Zij geldt als
dagvaarding. -/
@[artikel "376" 1, artikel "376" 2]
def art376_nadereOpgave (t : Tenlastelegging) (korteAanduiding mondelingEnSchriftelijk : Bool) : Bool :=
  !korteAanduiding || (mondelingEnSchriftelijk && t.opgaveFeit && t.tijd && t.plaats && t.voorschriften)

/-- Art. 376 lid 2 noemt alleen art. 261 lid 1: de omstandigheden (lid 2) hoeven in de nadere opgave niet te staan. -/
theorem art376_zonderOmstandigheden : art376_nadereOpgave ⟨true, true, true, true, false⟩ true true = true ∧
    (⟨true, true, true, true, false⟩ : Tenlastelegging).volledig = false := by decide

/-- Art. 377: na verwijzing begint het onderzoek bij de meervoudige kamer opnieuw, tenzij beide partijen instemmen met voortzetting. -/
@[artikel "377" 1, artikel "377" 2, artikel "377" 3]
def art377_hervatting (beidenStemmenIn : Bool) : Hervatting := art322_hervatting false true beidenStemmenIn

/-! ## Vonnis (art. 378–381) -/

/-- Waarom een mondeling vonnis volledig in het proces-verbaal moet (art. 378 lid 2, 395 lid 2 en 425 lid 3). -/
@[artikel "378" 2, artikel "395" 2, artikel "425" 3]
structure MondelingVonnis where
  /-- a: ambtshalve, op vordering of op verzoek bij de uitspraak bepaald. -/
  bijUitspraakBepaald : Bool := false
  /-- b: na zoveel maanden gevraagd. -/
  gevraagdNa : Option Nat := none
  /-- c: na zoveel maanden een gewoon rechtsmiddel. -/
  rechtsmiddelNa : Option Nat := none
  /-- c en d: een vonnis van art. 410a lid 1. -/
  art410a : Bool := false
  /-- d: verstek, zitting niet bekend, en getuigen, deskundigen of een benadeelde partij. -/
  verstekMetGetuigen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 378 lid 2 en 395 lid 2: aantekenen in het proces-verbaal? -/
@[artikel "378" 2, artikel "395" 2]
def MondelingVonnis.inProcesverbaal (v : MondelingVonnis) : Bool :=
  v.bijUitspraakBepaald || v.gevraagdNa.any (fun m => decide (m ≤ 3)) ||
    (v.rechtsmiddelNa.any (fun m => decide (m ≤ 3)) && !v.art410a) || (v.verstekMetGetuigen && !v.art410a)

/-- Art. 425 lid 3: bij de enkelvoudige kamer van het hof gelden de uitzonderingen (drie maanden, art. 410a) niet bij een rechtsmiddel en verstek. -/
@[artikel "425" 3]
def MondelingVonnis.inProcesverbaalHof (v : MondelingVonnis) : Bool :=
  v.bijUitspraakBepaald || v.gevraagdNa.any (fun m => decide (m ≤ 3)) || v.rechtsmiddelNa.isSome || v.verstekMetGetuigen

/-- **Tegen een laat ontdekt vonnis van de politierechter wordt soms nooit een uitgewerkt vonnis gemaakt; bij het hof altijd.** -/
theorem art425_ruimer (m : Nat) (h : 3 < m) : ({ rechtsmiddelNa := some m } : MondelingVonnis).inProcesverbaal = false ∧
    ({ rechtsmiddelNa := some m } : MondelingVonnis).inProcesverbaalHof = true := by
  have : ¬ m ≤ 3 := by omega
  simp [MondelingVonnis.inProcesverbaal, MondelingVonnis.inProcesverbaalHof, this]

/-- Hoe een vonnis wordt gewezen (art. 378 lid 1 en 379 lid 1). -/
@[artikel "378" 1, artikel "379" 1, artikel "395" 1, artikel "396" 1]
inductive Vonnisvorm where
  /-- Meteen of dezelfde dag. -/
  | mondeling
  /-- Uiterlijk de veertiende dag na de sluiting. -/
  | schriftelijk
  deriving DecidableEq, Repr

/-- Art. 378 lid 1, 379 lid 2 en 396 lid 2: is de uitspraak op tijd? Te laat: opnieuw onderzoeken (art. 345 lid 4). -/
@[artikel "378" 1, artikel "379" 2, artikel "379" 3, artikel "395" 1, artikel "396" 2, artikel "396" 3]
def Vonnisvorm.opTijd (gesloten uitspraak : Dag) : Vonnisvorm → Bool
  | .mondeling => decide (uitspraak = gesloten)
  | .schriftelijk => decide (uitspraak ≤ art345_uiterlijk gesloten)

/-- Art. 379 lid 1 en 396 lid 1: op verzoek móét schriftelijk vonnis worden gewezen, tenzij dat geen redelijk belang dient. -/
@[artikel "379" 1, artikel "396" 1]
def art379_schriftelijkVerplicht (gevraagd geenRedelijkBelang : Bool) : Bool := gevraagd && !geenRedelijkBelang

/-- Art. 378 lid 3–4, 378a, 380 en 395 lid 3–4, 395a, 397: zonder aantekening in het proces-verbaal komt binnen twee keer vierentwintig uur een
"stempelvonnis" op de kopie van de dagvaarding, in minuten. Het vervalt als alsnog een volledig vonnis komt; een ander kan een schriftelijk vonnis
uitspreken als de rechter verhinderd is. -/
@[artikel "378" 3, artikel "378" 4, artikel "378a" 1, artikel "378a" 2, artikel "378a" 3, artikel "378a" 4, artikel "378a" 5, artikel "380",
  artikel "395" 3, artikel "395" 4, artikel "395a" 1, artikel "395a" 2, artikel "395a" 3, artikel "395a" 4, artikel "397"]
def art378a_aantekening (inProcesverbaal schriftelijkVonnis : Bool) (minuten : Nat) : Bool :=
  !inProcesverbaal && !schriftelijkVonnis && decide (minuten ≤ etmaal 2)

/-- **Het stempelvonnis van de kantonrechter vermeldt de wettelijke voorschriften niet**, dat van de politierechter wel (art. 378a lid 2 onder 3°
tegenover 395a lid 2 onder 3°). -/
@[artikel "378a" 2, artikel "395a" 2]
def stempelvonnis_voorschriftenVereist (politierechter strafOpgelegd : Bool) : Bool := politierechter && strafOpgelegd

/-- Art. 381 en 397a: beide partijen kunnen op de zitting na de mededeling afstand doen van hun rechtsmiddel; het wordt aangetekend. -/
@[artikel "381" 1, artikel "381" 2, artikel "381" 3, artikel "397a" 1, artikel "397a" 2, artikel "397a" 3]
def art381_afstand (rechtsmiddelMeegedeeld afstandGedaan aangetekend : Bool) : Bool := rechtsmiddelMeegedeeld && afstandGedaan && aangetekend

end Wetgeving.WetboekVanStrafvordering
