import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.OntbindingEnVereffening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Kapitaalvennootschap

/-!
# Burgerlijk Wetboek Boek 2: gevolgen van verbod en ontbinding voor bestuurders en aandeelhouders (art. 2:20a en 2:22a)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het bestuursverbod na een verbodenverklaring (art. 2:20a) -/

/-- Iemand bij een verboden verklaarde rechtspersoon. -/
@[artikel "2:20a" 1]
structure BestuurderVanVerbodene where
  /-- Hij was bestuurder. -/
  bestuurder : Bool
  /-- Hij heeft "het beleid van de rechtspersoon … bepaald of mede … bepaald, als ware hij bestuurder". -/
  bepaaldeBeleid : Bool := false
  /-- De dag waarop de verbodenverklaring in kracht van gewijsde ging. -/
  verbodOnherroepelijk : Option Dag
  /-- Hem kan "geen ernstig verwijt" worden gemaakt (oordeel van de rechter). -/
  geenErnstigVerwijt : Bool := false
  /-- De duur die de rechter bepaalde; onder de drie jaar komt hij niet. -/
  jaren : Nat := 3
  deriving DecidableEq, Repr

/-- Art. 2:20a lid 1: het bestuursverbod treft hem: hij was bestuurder of bepaalde het beleid als ware hij bestuurder, en hem treft een ernstig verwijt. -/
@[artikel "2:20a" 1]
def BestuurderVanVerbodene.treftVerbod (b : BestuurderVanVerbodene) : Bool := (b.bestuurder || b.bepaaldeBeleid) && !b.geenErnstigVerwijt

/-- Art. 2:20a lid 1: hij kan op deze dag "geen bestuurder of commissaris van enige rechtspersoon zijn of worden". De rechtbank "regelt zo nodig alle overige gevolgen" van het
verbod (lid 2); dat is een bevoegdheid zonder voorwaarden, waar geen regel bij hoort. -/
@[artikel "2:20a" 1]
def BestuurderVanVerbodene.uitgesloten (b : BestuurderVanVerbodene) (op : Dag) : Bool :=
  b.treftVerbod &&
    b.verbodOnherroepelijk.any fun d => decide (d ≤ op) && decide (op ≤ Kalender.jarenLater d (max 3 b.jaren))

/-- Wiens griffier de uitspraak naar de Kamer van Koophandel stuurt. -/
@[artikel "2:20a" 3]
inductive Griffier where
  | rechtbank | gerechtshof
  deriving DecidableEq, Repr

/-- Art. 2:20a lid 3: wat er gebeurt met "de onherroepelijke uitspraak waarin een bestuursverbod is opgelegd": de griffier van de rechtbank, of bij hoger beroep van het gerechtshof,
biedt haar met bekwame spoed aan bij de Kamer van Koophandel, die de betrokkene zo nodig terstond uitschrijft, en het verbod komt in het handelsregister.
Uitkomst: (wie aanbiedt, waarna het verbod wordt geregistreerd; uitschrijven). -/
@[artikel "2:20a" 3]
def art2_20a_lid3_register (b : BestuurderVanVerbodene) (inHogerBeroep staatIngeschreven : Bool) : Option Griffier × Bool :=
  let opgelegd := b.treftVerbod && b.verbodOnherroepelijk.isSome
  (if opgelegd then some (if inHogerBeroep then .gerechtshof else .rechtbank) else none, opgelegd && staatIngeschreven)

vereist Faillissementswet art "106c" voor BestuurderVanVerbodene.uitgesloten omdat "art. 2:20a lid 4: de behandeling van een bestuursverbod, van overeenkomstige toepassing"
vereist Handelsregisterwet2007 art "29" voor art2_20a_lid3_register omdat "art. 2:20a lid 3: uitschrijving en registratie van het bestuursverbod"

/-- **Wie achter de schermen de leiding had, ontkomt niet**, en een kortere duur dan drie jaar bestaat niet: legt de rechter één jaar op, dan geldt op elke dag hetzelfde als bij drie jaar.
Zolang nog beroep openstaat, geldt het verbod niet, en zonder ernstig verwijt nooit. -/
theorem art2_20a_minstensDrieJaar (d j op : Nat) (v : Bool) (hj : j ≤ 3) (hd : d ≤ Kalender.jarenLater d 3) :
    let b : BestuurderVanVerbodene := { bestuurder := false, bepaaldeBeleid := true, verbodOnherroepelijk := some d, jaren := j }
    b.uitgesloten (Kalender.jarenLater d 3) = true ∧ b.uitgesloten op = ({ b with jaren := 3 } : BestuurderVanVerbodene).uitgesloten op ∧
    ({ b with verbodOnherroepelijk := none, geenErnstigVerwijt := v } : BestuurderVanVerbodene).uitgesloten d = false ∧
    ({ b with geenErnstigVerwijt := true } : BestuurderVanVerbodene).uitgesloten d = false := by
  simp [BestuurderVanVerbodene.uitgesloten, BestuurderVanVerbodene.treftVerbod, Nat.max_eq_left hj, hd]

/-- **Een verboden vereniging, maar een bestuurder zonder ernstig verwijt: dan komt er niets over hem in het handelsregister.** Anders biedt de griffier van het hoogste gerecht dat
over de feiten oordeelde de uitspraak aan, en wie nog als bestuurder staat ingeschreven, wordt uitgeschreven. Loopt er nog beroep, dan gebeurt er niets. -/
theorem art2_20a_lid3_verwijt (d : Dag) : let b : BestuurderVanVerbodene := { bestuurder := true, verbodOnherroepelijk := some d }
    art2_20a_lid3_register b false true = (some .rechtbank, true) ∧ art2_20a_lid3_register b true false = (some .gerechtshof, false) ∧
    art2_20a_lid3_register { b with geenErnstigVerwijt := true } false true = (none, false) ∧ art2_20a_lid3_register { b with bestuurder := false } false true = (none, false) ∧
    art2_20a_lid3_register { b with verbodOnherroepelijk := none } true true = (none, false) := by
  simp [art2_20a_lid3_register, BestuurderVanVerbodene.treftVerbod]

/-- **De laatste dag van het verbod is de dag drie jaar later.** Na een verbod op 1 maart 2026 kan hij op 2 maart 2029 weer beginnen, behalve als de rechter vijf jaar oplegde.
Het verbod volgt op een verbodenverklaring van art. 2:20 lid 1. -/
theorem art2_20a_einde : let w : Werkzaamheid := { bedreigtRechtsstaat := true }
    let b : BestuurderVanVerbodene := { bestuurder := true, verbodOnherroepelijk := if art2_20_lid1_verbieden true w then some (Datum.nr ⟨2026, 3, 1⟩) else none }
    b.uitgesloten (Datum.nr ⟨2029, 3, 1⟩) = true ∧ b.uitgesloten (Datum.nr ⟨2029, 3, 2⟩) = false ∧ b.uitgesloten (Datum.nr ⟨2026, 2, 28⟩) = false ∧
    ({ b with jaren := 5 } : BestuurderVanVerbodene).uitgesloten (Datum.nr ⟨2029, 3, 2⟩) = true ∧
    ({ b with jaren := 1 } : BestuurderVanVerbodene).uitgesloten (Datum.nr ⟨2029, 3, 1⟩) = true ∧
    ({ b with bestuurder := false } : BestuurderVanVerbodene).uitgesloten (Datum.nr ⟨2027, 3, 1⟩) = false := by decide +kernel

/-! ## Aandelen bevriezen voor de ontbinding (art. 2:22a) -/

/-- Hoe een aandeelhouder tegen het bevel opkomt. -/
@[artikel "2:22a" 2, artikel "2:22a" 4]
inductive Aandelenbevelverweer where
  | hogerBeroep
  /-- `wilOverdragen`: hij voert alleen aan dat hij zijn aandelen wil overdragen. -/
  | verzet (op : Dag) (wilOverdragen : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:22a lid 2 en 4: het verweer kan slagen. Tegen de beschikking staat geen hogere voorziening open, wel verzet binnen acht dagen na de betekening. -/
@[artikel "2:22a" 2, artikel "2:22a" 4]
def Aandelenbevelverweer.mogelijk (betekend : Dag) : Aandelenbevelverweer → Bool
  | .hogerBeroep => false
  | .verzet op wilOverdragen => binnenTermijn betekend (.dagen 8) (some op) && !wilOverdragen

/-- De dag waarop verzet is gedaan; een ander verweer is geen verzet. -/
@[artikel "2:22a" 4]
def Aandelenbevelverweer.verzetOp : Aandelenbevelverweer → Option Dag
  | .hogerBeroep => none
  | .verzet op _ => some op

/-- Een bevel dat aandeelhouders "de bevoegdheid tot het vervreemden, verpanden of met vruchtgebruik belasten van aandelen" ontzegt. -/
@[artikel "2:22a" 1, artikel "2:22a" 2]
structure Aandelenbevel where
  vorm : Rechtsvorm
  /-- Gevraagd door het openbaar ministerie, voor of bij zijn verzoek tot ontbinding. -/
  opVerzoekOM : Bool := true
  /-- De dag waarop het openbaar ministerie om dit bevel vroeg. -/
  verzochtOp : Dag
  gegevenOp : Dag
  /-- Lid 2: de laatste dag waarop het verzoek tot ontbinding moet zijn ingesteld. -/
  verzoekUiterlijk : Dag
  verzoekIngesteld : Option Dag := none
  /-- De dag waarop de uitspraak op dat verzoek in kracht van gewijsde ging. -/
  uitspraakOnherroepelijk : Option Dag := none
  /-- De dag waarop de beschikking aan de aandeelhouders is betekend. -/
  betekendOp : Option Dag := none
  verweer : Option Aandelenbevelverweer := none
  /-- De dag waarop de voorzieningenrechter het bevel in kort geding schorste. -/
  geschorstOp : Option Dag := none
  /-- De dag waarop het bevel na verzet is vernietigd of door de rechter is ingetrokken. -/
  opgehevenOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2:22a lid 1 en 2: de rechter kan het bevel geven: op verzoek van het openbaar ministerie, bij een nv of bv, "na summier onderzoek" (wat daaruit bleek is een oordeel), en alleen
"onder voorwaarde" dat het verzoek tot ontbinding binnen een bepaalde termijn wordt ingesteld. -/
@[artikel "2:22a" 1, artikel "2:22a" 2]
def art2_22a_kanBevelen (vorm : Rechtsvorm) (verzoekOM grondNaSummierOnderzoek termijnBepaald : Bool) : Bool :=
  [Rechtsvorm.naamlozeVennootschap, .beslotenVennootschap].contains vorm && verzoekOM && grondNaSummierOnderzoek && termijnBepaald

/-- Art. 2:22a lid 4: verzet "schorst het bevel niet"; dat kan alleen de voorzieningenrechter in kort geding, op of na de dag van het verzet.
Een uitgesproken schorsing werkt, ook als het verzet later te laat of ongegrond blijkt. -/
@[artikel "2:22a" 4]
def Aandelenbevel.geschorst (b : Aandelenbevel) (op : Dag) : Bool :=
  b.geschorstOp.any fun s => decide (s ≤ op) && (b.verweer.bind (·.verzetOp)).any (· ≤ s)

/-- Art. 2:22a lid 1, 2 en 4: het bevel geldt op deze dag. Het is gevraagd "Voor of bij" het verzoek tot ontbinding, niet daarna. Stelt het openbaar ministerie dat verzoek niet op tijd in,
dan vervalt het bevel. Een geschorst, vernietigd of ingetrokken bevel geldt ook niet. -/
@[artikel "2:22a" 1, artikel "2:22a" 2, artikel "2:22a" 4]
def Aandelenbevel.geldt (b : Aandelenbevel) (op : Dag) : Bool :=
  art2_22a_kanBevelen b.vorm b.opVerzoekOM true true && b.verzoekIngesteld.all (b.verzochtOp ≤ ·) && decide (b.gegevenOp ≤ op) &&
    !b.geschorst op && b.opgehevenOp.all (op < ·) &&
    b.uitspraakOnherroepelijk.all (op < ·) && (decide (op ≤ b.verzoekUiterlijk) || b.verzoekIngesteld.any (· ≤ b.verzoekUiterlijk))

/-- Wat iemand met een aandeel wil doen. -/
@[artikel "2:22a" 1]
inductive Aandelenhandeling where
  | vervreemden | verpanden | vruchtgebruik
  /-- Bijvoorbeeld stemmen of dividend ontvangen. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 2:22a lid 1: de handeling is de aandeelhouder ontzegd. -/
@[artikel "2:22a" 1]
def Aandelenbevel.verbiedt (b : Aandelenbevel) (op : Dag) (h : Aandelenhandeling) : Bool := b.geldt op && h != .andere

/-- Art. 2:22a lid 3: een betekening op tijd: "onverwijld, zo mogelijk op dezelfde dag". Op de dag van de beschikking is altijd goed; `onverwijld` is het oordeel over een latere dag. -/
@[artikel "2:22a" 3]
def Aandelenbevel.betekeningOpTijd (b : Aandelenbevel) (betekend : Option Dag) (onverwijld : Bool) : Bool :=
  betekend.any fun d => d == b.gegevenOp || (decide (b.gegevenOp < d) && onverwijld)

/-- Art. 2:22a lid 3 en 5: wat er op papier moet gebeuren: de beschikking onverwijld betekend aan de aandeelhouders (`betekendOp`) en de vennootschap en ingeschreven in het
handelsregister, en het verzoek tot ontbinding binnen acht dagen na het instellen betekend aan de aandeelhouder. -/
@[artikel "2:22a" 3, artikel "2:22a" 5]
def Aandelenbevel.bekendgemaakt (b : Aandelenbevel) (aanVennootschap : Option Dag) (onverwijld ingeschreven : Bool) (verzoekBetekend : Option Dag) : Bool :=
  b.betekeningOpTijd b.betekendOp onverwijld && b.betekeningOpTijd aanVennootschap onverwijld && ingeschreven && b.verzoekIngesteld.all fun i => binnenTermijn i (.dagen 8) verzoekBetekend

/-- **De aandeelhouder mag blijven stemmen maar niet verkopen, en dat hij wil verkopen is geen argument.** Laat het openbaar ministerie zijn termijn lopen, dan is het bevel weg. Voor
een stichting bestaat het niet: die heeft geen aandelen. -/
theorem art2_22a_bevel : let d := Datum.nr ⟨2026, 9, 1⟩
    let b : Aandelenbevel := { vorm := .naamlozeVennootschap, verzochtOp := d, gegevenOp := d, betekendOp := some d, verzoekUiterlijk := d + 14 }
    b.verbiedt (d + 14) .vervreemden = true ∧ b.verbiedt (d + 14) .andere = false ∧ b.geldt (d + 15) = false ∧
    ({ b with verzoekIngesteld := some (d + 14) } : Aandelenbevel).geldt (d + 100) = true ∧ ({ b with verzoekIngesteld := some (d + 15) } : Aandelenbevel).geldt (d + 100) = false ∧
    ({ b with verzoekIngesteld := some d, uitspraakOnherroepelijk := some (d + 90) } : Aandelenbevel).geldt (d + 90) = false ∧
    ({ b with vorm := .stichting } : Aandelenbevel).geldt d = false ∧ b.geldt (d - 1) = false ∧
    (Aandelenbevelverweer.verzet (d + 8) false).mogelijk d = true ∧ (Aandelenbevelverweer.verzet (d + 9) false).mogelijk d = false ∧
    (Aandelenbevelverweer.verzet (d + 1) true).mogelijk d = false ∧ Aandelenbevelverweer.hogerBeroep.mogelijk d = false ∧
    ({ b with verzoekIngesteld := some d } : Aandelenbevel).bekendgemaakt (some d) false true (some (d + 9)) = false ∧
    ({ b with verzoekIngesteld := some d } : Aandelenbevel).bekendgemaakt (some d) false true (some (d + 8)) = true ∧ b.bekendgemaakt (some d) false false none = false := by decide +kernel

/-- **Het bevel werkt op de dag zelf**, en zolang het verzoek tot ontbinding nog niet is ingesteld, valt er nog niets aan de aandeelhouder te betekenen. -/
theorem art2_22a_eersteDag : let d := Datum.nr ⟨2026, 9, 1⟩
    let b : Aandelenbevel := { vorm := .beslotenVennootschap, verzochtOp := d, gegevenOp := d, betekendOp := some d, verzoekUiterlijk := d + 14 }
    b.geldt d = true ∧ b.bekendgemaakt (some d) false true none = true ∧ b.bekendgemaakt none true true none = false ∧ ({ b with opVerzoekOM := false } : Aandelenbevel).geldt d = false := by decide +kernel

/-- **De deurwaarder komt meteen.** Dezelfde dag is altijd goed, een latere dag alleen als dat nog onverwijld is; twee maanden wachten is dat niet. De aandeelhouders en de vennootschap
krijgen de beschikking allebei. -/
theorem art2_22a_lid3_onverwijld : let d := Datum.nr ⟨2026, 9, 1⟩
    let b : Aandelenbevel := { vorm := .beslotenVennootschap, verzochtOp := d, gegevenOp := d, verzoekUiterlijk := d + 14, betekendOp := some (d + 60) }
    b.bekendgemaakt (some d) false true none = false ∧ ({ b with betekendOp := some (d + 1) } : Aandelenbevel).bekendgemaakt (some d) true true none = true ∧
    ({ b with betekendOp := some d } : Aandelenbevel).bekendgemaakt (some (d + 60)) false true none = false ∧ ({ b with betekendOp := none } : Aandelenbevel).bekendgemaakt (some d) true true none = false ∧
    ({ b with betekendOp := some (d - 1) } : Aandelenbevel).bekendgemaakt (some d) true true none = false := by decide +kernel

/-- **Verzet alleen maakt de aandelen niet vrij; een schorsing in kort geding of een gewonnen verzet wel.** Zonder verzet heeft de voorzieningenrechter niets te schorsen, maar heeft hij geschorst, dan
doet het er niet toe of het verzet later slaagt. Een bevel dat
pas na het verzoek tot ontbinding is gevraagd, werkt niet, en zonder summier onderzoek of een termijn voor dat verzoek kan de rechter het niet geven. -/
theorem art2_22a_lid4_schorsing : let d := Datum.nr ⟨2026, 9, 1⟩
    let b : Aandelenbevel := { vorm := .naamlozeVennootschap, verzochtOp := d, gegevenOp := d, verzoekUiterlijk := d + 14, verzoekIngesteld := some d, betekendOp := some d, verweer := some (.verzet (d + 8) false) }
    b.verbiedt (d + 20) .vervreemden = true ∧ ({ b with geschorstOp := some (d + 10) } : Aandelenbevel).verbiedt (d + 9) .vervreemden = true ∧
    ({ b with geschorstOp := some (d + 10) } : Aandelenbevel).verbiedt (d + 10) .vervreemden = false ∧
    ({ b with geschorstOp := some (d + 10), verweer := none } : Aandelenbevel).verbiedt (d + 10) .vervreemden = true ∧
    ({ b with geschorstOp := some (d + 10), verweer := some .hogerBeroep } : Aandelenbevel).verbiedt (d + 10) .vervreemden = true ∧
    ({ b with geschorstOp := some (d + 7) } : Aandelenbevel).verbiedt (d + 10) .vervreemden = true ∧ ({ b with geschorstOp := some (d + 8) } : Aandelenbevel).verbiedt (d + 10) .vervreemden = false ∧
    ({ b with geschorstOp := some (d + 10), verweer := some (.verzet (d + 8) true) } : Aandelenbevel).verbiedt (d + 10) .vervreemden = false ∧
    ({ b with opgehevenOp := some (d + 30) } : Aandelenbevel).verbiedt (d + 29) .verpanden = true ∧ ({ b with opgehevenOp := some (d + 30) } : Aandelenbevel).verbiedt (d + 30) .verpanden = false ∧
    ({ b with verzoekIngesteld := some (d - 60) } : Aandelenbevel).verbiedt d .vervreemden = false ∧
    art2_22a_kanBevelen .naamlozeVennootschap true true true = true ∧ art2_22a_kanBevelen .naamlozeVennootschap true false true = false ∧
    art2_22a_kanBevelen .naamlozeVennootschap true true false = false ∧ art2_22a_kanBevelen .stichting true true true = false := by decide +kernel

/-! ## Tijdens het geding (art. 2:20a lid 4) -/

/-- Art. 2:20a lid 4 met art. 106c lid 3–5 van de Faillissementswet: wat de rechtbank bij een verzoek tot verbodenverklaring met een bestuurder van andere rechtspersonen kan doen. Uitkomst: (schorsen, tijdelijk iemand
aanstellen). Schorsen kan op verzoek van het openbaar ministerie, zolang het geding duurt; een tijdelijke bestuurder kan daarbij, of als het verbod een rechtspersoon zonder bestuurder of commissaris laat. -/
@[artikel "2:20a" 4]
def art2_20a_lid4_maatregelen (gedingLoopt verzoekOM zonderBestuurderDoorVerbod : Bool) : Bool × Bool :=
  let schorsen := gedingLoopt && verzoekOM
  (schorsen, schorsen || zonderBestuurderDoorVerbod)

/-- **De andere bedrijven van een verdachte bestuurder komen niet zonder leiding te zitten.** Na het geding is een schorsing voorbij, maar een vervanger kan er nog komen. -/
theorem art2_20a_lid4_vervanger : art2_20a_lid4_maatregelen true true false = (true, true) ∧ art2_20a_lid4_maatregelen false true false = (false, false) ∧ art2_20a_lid4_maatregelen false false true = (false, true) ∧
    art2_20a_lid4_maatregelen true false false = (false, false) := by decide

/-- Een andere rechtspersoon waarvan de betrokkene bestuurder of commissaris is (art. 106c lid 1 en 2 Fw). -/
@[artikel "2:20a" 4]
structure AndereRechtspersoon where
  /-- Bij het verzoek zit haar uittreksel uit het handelsregister. -/
  uittrekselOvergelegd : Bool
  /-- De rechtbank stelde haar in de gelegenheid haar zienswijze te geven. -/
  zienswijzeGevraagd : Bool
  /-- `some enige`: de betrokkene zelf voerde voor haar het woord; `enige`: hij is haar enige bestuurder. -/
  vertegenwoordigdDoorBetrokkene : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:20a lid 4 met art. 106c lid 1 en 2 Fw: het verzoek tot verbodenverklaring is goed voorbereid: van elke andere rechtspersoon is een uittreksel overgelegd en elke kon haar zienswijze
geven, niet bij monde van de betrokkene, "tenzij deze de enige bestuurder van de betrokken rechtspersoon is". -/
@[artikel "2:20a" 4]
def art2_20a_lid4_gehoord (anderen : List AndereRechtspersoon) : Bool :=
  anderen.all fun a => a.uittrekselOvergelegd && a.zienswijzeGevraagd && a.vertegenwoordigdDoorBetrokkene.getD true

/-- Art. 2:20a lid 4 met art. 106c lid 6 Fw: de inschrijving in het handelsregister klopt: een schorsing of tijdelijke aanstelling staat er "voor de duur van" die maatregel, en niet langer. -/
@[artikel "2:20a" 4]
def art2_20a_lid4_inschrijvingKlopt (maatregelLoopt staatIngeschreven : Bool) : Bool := maatregelLoopt == staatIngeschreven

/-- **De verdachte bestuurder kan niet namens zijn andere bedrijf zeggen dat het zonder hem niet gaat**, behalve als er niemand anders is. Na het geding is de schorsing voorbij en moet zij ook
uit het register. -/
theorem art2_20a_lid4_zienswijze (s : Bool) : art2_20a_lid4_gehoord [⟨true, true, some false⟩] = false ∧ art2_20a_lid4_gehoord [⟨true, true, some true⟩, ⟨true, true, none⟩] = true ∧
    art2_20a_lid4_gehoord [⟨true, true, none⟩, ⟨false, true, none⟩] = false ∧ art2_20a_lid4_gehoord [⟨true, false, none⟩] = false ∧
    art2_20a_lid4_inschrijvingKlopt (art2_20a_lid4_maatregelen true true false).1 s = s ∧ art2_20a_lid4_inschrijvingKlopt (art2_20a_lid4_maatregelen false true false).1 s = !s := by cases s <;> decide

end Wetgeving.BurgerlijkWetboek
