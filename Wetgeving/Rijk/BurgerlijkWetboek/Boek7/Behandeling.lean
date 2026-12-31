import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Levensonderhoud
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Opdracht

/-!
# Burgerlijk Wetboek Boek 7: de overeenkomst inzake geneeskundige behandeling (art. 7:446, 7:447, 7:460–7:464 en 7:468)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Hier staat wat een behandelingsovereenkomst is, wie haar kan sluiten, hoe zij eindigt, het loon, de aansprakelijkheid van het ziekenhuis, wat ook zonder
overeenkomst geldt en waarvan niet mag worden afgeweken. De toestemming en de informatie (7:448–7:451, 7:465 en 7:466) staan in `BehandelingToestemming.lean`, het
dossier en het geheim (7:452–7:459 en 7:467) in `BehandelingDossier.lean`.

**Lezingen.**
1. *Ziekenhuis (7:462 lid 2).* "waar zorg … wordt verleend waarop aanspraak bestaat" slaat hier op elk van de drie instellingen en op een afdeling daarvan. Andere lezing:
   alleen op de afdeling. Een abortuskliniek is zonder die eis een ziekenhuis.
2. *Geen beperking van aansprakelijkheid (7:463).* Het artikel noemt geen gevolg en ook niet wie het beschermt. Wij lezen het als bescherming van één partij, de opdrachtgever of patiënt, dus is een beding
   vernietigbaar (3:40 lid 2). Andere lezing: nietig.
3. *Loon (7:461).* "behoudens voor zover": wat de hulpverlener op grond van de wet krijgt, gaat van het loon af. Wat uit de overeenkomst "anders voortvloeit", gaat voor, ook als de
   hulpverlener dan dubbel wordt betaald.

**Ontbreekt in Lean.** De Wet langdurige zorg en de Wet afbreking zwangerschap (7:462 lid 2).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat een behandelingsovereenkomst is (art. 7:446) -/

/-- Waartoe een verrichting strekt (art. 7:446 lid 2 onder a). Onderzoeken en raad geven horen daarbij. -/
@[artikel "7:446" 2]
inductive Zorgdoel where
  | genezen
  /-- "hem voor het ontstaan van een ziekte te behoeden" -/
  | behoeden
  /-- "zijn gezondheidstoestand te beoordelen" -/
  | beoordelen
  | verloskundigeBijstand
  /-- Iets anders, zoals een cosmetische ingreep. -/
  | ander
  deriving DecidableEq, Repr

/-- Een handeling van een hulpverlener. -/
@[artikel "7:446" 1, artikel "7:446" 2]
structure Zorghandeling where
  /-- "rechtstreeks betrekking hebbende op een persoon" -/
  opPersoon : Bool := true
  doel : Zorgdoel := .genezen
  /-- Lid 2 onder b: verricht door een arts of tandarts "in die hoedanigheid". -/
  doorArtsOfTandarts : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:446 lid 2: een handeling op het gebied van de geneeskunst: met een doel van onder a, of een andere handeling door een arts of tandarts (onder b). -/
@[artikel "7:446" 2]
def Zorghandeling.geneeskunst (h : Zorghandeling) : Bool := h.opPersoon && (h.doel != .ander || h.doorArtsOfTandarts)

/-- Een verrichting, met wat lid 3 erbij rekent. -/
@[artikel "7:446" 3]
inductive Zorgverrichting where
  | handeling (h : Zorghandeling)
  /-- Verplegen en verzorgen van de patiënt in het kader van zo'n handeling. -/
  | verplegenEnVerzorgen (inKaderVan : Zorghandeling)
  /-- Zorgen voor de materiële omstandigheden waaronder zo'n handeling kan worden verricht, zoals een bed. `voorPatient`: rechtstreeks ten behoeve van de patiënt. -/
  | materieleOmstandigheden (inKaderVan : Zorghandeling) (voorPatient : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:446 lid 2 en 3: telt de verrichting als handeling op het gebied van de geneeskunst? -/
@[artikel "7:446" 2, artikel "7:446" 3]
def Zorgverrichting.geneeskunst : Zorgverrichting → Bool
  | .handeling h | .verplegenEnVerzorgen h => h.geneeskunst
  | .materieleOmstandigheden h voorPatient => h.geneeskunst && voorPatient

/-- Waarmee een keuring verband houdt (art. 7:446 lid 4). -/
@[artikel "7:446" 4]
inductive Keuringsverband where
  /-- "de vaststelling van aanspraken of verplichtingen", zoals een uitkering. -/
  | aansprakenOfVerplichtingen
  /-- "de toelating tot een verzekering of voorziening" -/
  | verzekeringOfVoorziening
  | opleiding
  /-- "een arbeidsverhouding of de uitvoering van bepaalde werkzaamheden" -/
  | arbeidOfWerkzaamheden
  /-- Een ander verband, zoals een second opinion voor de eigen huisarts. -/
  | ander
  deriving DecidableEq, Repr

/-- Een verrichting in opdracht van een ander dan de onderzochte persoon (art. 7:446 lid 4). -/
@[artikel "7:446" 4]
structure Keuring where
  /-- Beoordeling van de gezondheidstoestand of medische begeleiding; behandelen valt er niet onder. -/
  beoordelingOfBegeleiding : Bool := true
  verband : Keuringsverband
  deriving DecidableEq, Repr

/-- Art. 7:446 lid 4: beoordelen of begeleiden in opdracht van een ander, in een van de genoemde verbanden. -/
@[artikel "7:446" 4]
def Keuring.vanLid4 (k : Keuring) : Bool := k.beoordelingOfBegeleiding && k.verband != .ander

/-- Een medische handeling, met wat art. 7:446 erover vraagt. -/
@[artikel "7:446" 1, artikel "7:446" 2, artikel "7:446" 4]
structure Behandeling where
  /-- "in de uitoefening van een geneeskundig beroep of bedrijf" -/
  geneeskundigBeroep : Bool := true
  verrichting : Zorgverrichting := .handeling {}
  /-- De hulpverlener, een mens of een rechtspersoon, heeft zich tegenover een opdrachtgever verbonden. -/
  overeenkomst : Bool := true
  /-- De patiënt is de opdrachtgever of "een bepaalde derde". -/
  bepaaldePatient : Bool := true
  /-- De opdracht komt van een ander dan de onderzochte persoon. -/
  keuring : Option Keuring := none
  deriving DecidableEq, Repr

/-- Valt de handeling onder lid 4? -/
@[artikel "7:446" 4]
def Behandeling.keuringVoorAnder (b : Behandeling) : Bool := b.keuring.any (·.vanLid4)

/-- Art. 7:446 lid 1 en 4: er is een behandelingsovereenkomst. -/
@[artikel "7:446" 1, artikel "7:446" 4]
def Behandeling.behandelingsovereenkomst (b : Behandeling) : Bool :=
  b.geneeskundigBeroep && b.verrichting.geneeskunst && b.overeenkomst && b.bepaaldePatient && !b.keuringVoorAnder

/-- **Een cosmetische ingreep valt er alleen onder als een arts of tandarts haar doet. Verpleging en een bed horen erbij als de behandeling er zelf onder valt.** -/
theorem art7_446_lid2_lid3 :
    let botox (arts : Bool) : Zorghandeling := { doel := .ander, doorArtsOfTandarts := arts }
    (∀ d : Zorgdoel, d ≠ .ander → ({ doel := d } : Zorghandeling).geneeskunst = true ∧ ({ opPersoon := false, doel := d, doorArtsOfTandarts := true } : Zorghandeling).geneeskunst = false) ∧
    (botox true).geneeskunst = true ∧ (botox false).geneeskunst = false ∧
    (Zorgverrichting.verplegenEnVerzorgen (botox false)).geneeskunst = false ∧ (Zorgverrichting.verplegenEnVerzorgen {}).geneeskunst = true ∧
    (Zorgverrichting.materieleOmstandigheden {} true).geneeskunst = true ∧ (Zorgverrichting.materieleOmstandigheden {} false).geneeskunst = false := by
  refine ⟨?_, by decide⟩
  intro d h; cases d <;> simp_all <;> decide

/-- **Een keuring voor een verzekeraar, school of baas is geen behandelingsovereenkomst. Behandelen in opdracht van een ander wel, en een oordeel voor iets anders ook.** Zonder overeenkomst,
buiten beroep of voor een onbepaalde groep is er evenmin een. -/
theorem art7_446_lid4_keuring :
    (∀ v : Keuringsverband, ({ keuring := some { verband := v } } : Behandeling).behandelingsovereenkomst = (v == .ander)) ∧
    (∀ v : Keuringsverband, ({ keuring := some { beoordelingOfBegeleiding := false, verband := v } } : Behandeling).behandelingsovereenkomst = true) ∧
    ({} : Behandeling).behandelingsovereenkomst = true ∧ ({ overeenkomst := false } : Behandeling).behandelingsovereenkomst = false ∧
    ({ geneeskundigBeroep := false } : Behandeling).behandelingsovereenkomst = false ∧ ({ bepaaldePatient := false } : Behandeling).behandelingsovereenkomst = false := by
  refine ⟨?_, ?_, by decide⟩ <;> intro v <;> cases v <;> decide

/-! ## Een patiënt van zestien of zeventien (art. 7:447) -/

/-- Wat een minderjarige rond een behandeling doet (art. 7:447 lid 1 en 3). -/
@[artikel "7:447" 1, artikel "7:447" 3]
inductive Behandelhandeling where
  /-- Een behandelingsovereenkomst sluiten. `voorZichzelf`: "ten behoeve van zichzelf". -/
  | sluiten (voorZichzelf : Bool)
  /-- Een andere rechtshandeling. `onmiddellijkVerband`: zij houdt onmiddellijk verband met die overeenkomst. -/
  | rechtshandeling (onmiddellijkVerband : Bool)
  /-- Optreden in en buiten rechte. `overDeBehandeling`: in een aangelegenheid die op die overeenkomst betrekking heeft. -/
  | optreden (overDeBehandeling : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:447 lid 1 en 3: valt deze handeling onder het artikel, voor "een minderjarige die de leeftijd van zestien jaren heeft bereikt"? -/
@[artikel "7:447" 1, artikel "7:447" 3]
def art7_447_bekwaam (geboren op : Datum) (h : Behandelhandeling) : Bool :=
  art1_233_minderjarig geboren op && geboren.leeftijdBereikt op 16 && match h with
    | .sluiten x | .rechtshandeling x | .optreden x => x

/-- Is iemand bekwaam voor deze handeling? Een meerderjarige wel. Een minderjarige volgens art. 1:234, "voor zover de wet niet anders bepaalt": art. 7:447 is zo'n bepaling. Art. 1:234 gaat over
rechtshandelingen; voor optreden in en buiten rechte is er voor een minderjarige alleen art. 7:447 lid 3. -/
@[artikel "7:447" 1, artikel "7:447" 3, artikel "1:234" 1]
def Behandelhandeling.bekwaam (h : Behandelhandeling) (geboren op : Datum) (toestemming : Vertegenwoordigerstoestemming) (gebruikelijk : Bool) : Bool :=
  !art1_233_minderjarig geboren op || art7_447_bekwaam geboren op h || match h with
    | .sluiten _ | .rechtshandeling _ => art1_234_bekwaam .overig toestemming gebruikelijk
    | .optreden _ => false

/-- Art. 7:447 lid 2: is de minderjarige volgens dit artikel aansprakelijk voor de verbintenissen uit deze handeling? Alleen "daaruit", dus uit een overeenkomst of rechtshandeling van lid 1. De plicht van zijn ouders tot voorziening in de kosten van
verzorging en opvoeding (art. 1:404) blijft daarnaast bestaan. `(kind, ouders)`. -/
@[artikel "7:447" 2]
def art7_447_lid2_gebonden (geboren op : Datum) (h : Behandelhandeling) : Bool × Bool :=
  ((match h with
    | .sluiten _ | .rechtshandeling _ => art7_447_bekwaam geboren op h
    | .optreden _ => false), art1_233_minderjarig geboren op && Onderhoudsband.ouder.plichtig (geboren.volleJaren op) false)

/-- **Wie zestien is, kan zonder zijn ouders naar de dokter, ook als zij het verbieden, maar hij kan geen behandeling voor een ander afspreken.** De dag voor zijn zestiende verjaardag heeft hij toestemming nodig.
Wat niets met de behandeling te maken heeft, blijft bij de gewone regel. -/
theorem art7_447_zestien :
    let g : Datum := ⟨2010, 6, 15⟩
    let jarig : Datum := ⟨2026, 6, 15⟩
    let eerder : Datum := ⟨2026, 6, 14⟩
    (Behandelhandeling.sluiten true).bekwaam g jarig .geweigerd false = true ∧ (Behandelhandeling.sluiten true).bekwaam g eerder .geweigerd false = false ∧
    (Behandelhandeling.sluiten true).bekwaam g eerder .bepaald false = true ∧ (Behandelhandeling.sluiten false).bekwaam g jarig .geen false = false ∧
    (Behandelhandeling.rechtshandeling true).bekwaam g jarig .geen false = true ∧ (Behandelhandeling.rechtshandeling false).bekwaam g jarig .geen false = false ∧
    (Behandelhandeling.optreden true).bekwaam g jarig .geen false = true ∧ (Behandelhandeling.optreden true).bekwaam g eerder .bepaald true = false ∧ (Behandelhandeling.optreden false).bekwaam g jarig .geen false = false ∧
    (Behandelhandeling.sluiten false).bekwaam g ⟨2028, 6, 15⟩ .geen false = true := by decide

/-- **De zestienjarige moet de rekening zelf betalen, en zijn ouders houden hun onderhoudsplicht.** Een vijftienjarige is dat volgens dit artikel niet, en een meerderjarige valt erbuiten. Wie
alleen in rechte optreedt, gaat daarmee geen verbintenis aan. -/
theorem art7_447_lid2_rekening :
    art7_447_lid2_gebonden ⟨2010, 6, 15⟩ ⟨2026, 6, 15⟩ (.sluiten true) = (true, true) ∧
    art7_447_lid2_gebonden ⟨2010, 6, 15⟩ ⟨2026, 6, 14⟩ (.sluiten true) = (false, true) ∧
    art7_447_lid2_gebonden ⟨2006, 6, 15⟩ ⟨2026, 6, 14⟩ (.sluiten true) = (false, false) ∧
    art7_447_lid2_gebonden ⟨2010, 6, 15⟩ ⟨2026, 6, 15⟩ (.optreden true) = (false, true) := by decide

/-! ## Opzeggen en loon (art. 7:460 en 7:461) -/

/-- Art. 7:460: de hulpverlener kan alleen om gewichtige redenen opzeggen. Voor de opdrachtgever geldt art. 7:408 lid 1: hij kan altijd opzeggen. -/
@[artikel "7:460"]
def art7_460_opzeggen (o : Opzegging) : Bool := o.toegestaan && (o.doorOpdrachtgever || o.gewichtigeRedenen)

/-- **Een arts kan een behandeling van onbepaalde duur niet zomaar opzeggen, al mag een andere opdrachtnemer dat wel (7:408 lid 2).** Met een gewichtige reden kan het, en de opdrachtgever kan altijd opzeggen. -/
theorem art7_460_strengerDan408 :
    let o : Opzegging := { Opzegging.beroepsmatig with onbepaaldeDuur := true, eindigtDoorVolbrenging := false }
    o.toegestaan = true ∧ art7_460_opzeggen o = false ∧ art7_460_opzeggen { o with gewichtigeRedenen := true } = true ∧
    (∀ p : Opzegging, art7_460_opzeggen { p with doorOpdrachtgever := true } = true) ∧
    (∀ p : Opzegging, art7_460_opzeggen { p with doorOpdrachtgever := false } = p.gewichtigeRedenen) := by
  refine ⟨by decide, by decide, by decide, fun p => by simp [art7_460_opzeggen, Opzegging.toegestaan], fun p => ?_⟩
  cases h : p.gewichtigeRedenen <;> simp [art7_460_opzeggen, Opzegging.toegestaan]

/-- Art. 7:461: het loon in centen dat de opdrachtgever schuldig is. De hoogte volgt uit art. 7:405 lid 2. `krachtensWet`: het loon dat de hulpverlener voor dit werk op grond van de wet
ontvangt. `anders`: het bedrag dat volgens de overeenkomst in de plaats komt (lezing 3). -/
@[artikel "7:461", artikel "7:405" 2]
def art7_461_loon (bedongen gebruikelijk : Option Nat) (redelijk krachtensWet : Nat) (anders : Option Nat) : Nat :=
  anders.getD (art7_405_lid2_loon true bedongen gebruikelijk redelijk - krachtensWet)

/-- **Wat de wet al vergoedt, betaalt de opdrachtgever niet nog eens, en de rest wel, tenzij iets anders is afgesproken.** Een afspraak dat de behandeling gratis is, gaat bijvoorbeeld voor. -/
theorem art7_461_voorZover : art7_461_loon (some 10000) none 8000 0 none = 10000 ∧ art7_461_loon (some 10000) none 8000 7000 none = 3000 ∧
    art7_461_loon none none 8000 8000 none = 0 ∧ art7_461_loon none (some 9000) 8000 0 none = 9000 ∧ art7_461_loon (some 10000) none 8000 0 (some 0) = 0 := by decide

/-! ## Het ziekenhuis (art. 7:462 en 7:463) -/

/-- Waar een verrichting plaatsvindt (art. 7:462 lid 2). `verzekerdeZorg`: er wordt zorg of een andere dienst verleend waarop aanspraak bestaat volgens art. 3.1.1 van de Wet langdurige zorg of
een zorgverzekering. -/
@[artikel "7:462" 2]
inductive Behandelplaats where
  | ziekenhuis (verzekerdeZorg : Bool)
  | verpleeginrichting (verzekerdeZorg : Bool)
  | gehandicapteninrichting (verzekerdeZorg : Bool)
  /-- Een afdeling van een van die drie. -/
  | afdeling (verzekerdeZorg : Bool)
  /-- In de zin van de Wet afbreking zwangerschap. -/
  | abortuskliniek
  /-- Bijvoorbeeld een huisartsenpraktijk of een privékliniek. -/
  | elders
  deriving DecidableEq, Repr

/-- Art. 7:462 lid 2: is dit een ziekenhuis in de zin van lid 1 (lezing 1)? -/
@[artikel "7:462" 2]
def Behandelplaats.isZiekenhuis : Behandelplaats → Bool
  | .ziekenhuis v | .verpleeginrichting v | .gehandicapteninrichting v | .afdeling v => v
  | .abortuskliniek => true
  | .elders => false

vereist Zorgverzekeringswet art "1" voor Behandelplaats.isZiekenhuis omdat "wat een zorgverzekering is (onderdeel d)"

/-- Wie voor een tekortkoming bij een behandeling aansprakelijk is. -/
@[artikel "7:462" 1]
inductive Zorgaansprakelijke where
  | hulpverlener
  | ziekenhuis
  deriving DecidableEq, Repr

/-- Art. 7:462 lid 1: wie op dag `d` schadeplichtig is voor een tekortkoming bij een verrichting. Het ziekenhuis dat geen partij is, is mede aansprakelijk "als ware het zelf bij de overeenkomst partij", dus volgens
dezelfde regels van Boek 6. `ziekenhuisIsPartij`: de overeenkomst is met het ziekenhuis gesloten; dan is dat zelf de hulpverlener. -/
@[artikel "7:462" 1]
def art7_462_lid1_aansprakelijk (plaats : Behandelplaats) (ziekenhuisIsPartij : Bool) (t : Tekortkoming) (d : Dag) : List Zorgaansprakelijke :=
  if t.schadeplichtig d then .hulpverlener :: (if plaats.isZiekenhuis && !ziekenhuisIsPartij then [.ziekenhuis] else []) else []

/-- **Maakt een zelfstandige specialist in een ziekenhuis een fout, dan kan de patiënt ook het ziekenhuis aanspreken.** In een eigen praktijk niet, en zonder schadeplicht van de hulpverlener is er voor geen van beide
een. Zorg die niet onder een verzekering valt, telt alleen in een abortuskliniek. -/
theorem art7_462_mede (t : Tekortkoming) (d : Dag) (h : t.schadeplichtig d = true) :
    art7_462_lid1_aansprakelijk (.ziekenhuis true) false t d = [.hulpverlener, .ziekenhuis] ∧ art7_462_lid1_aansprakelijk (.ziekenhuis true) true t d = [.hulpverlener] ∧
    art7_462_lid1_aansprakelijk .elders false t d = [.hulpverlener] ∧ art7_462_lid1_aansprakelijk .abortuskliniek false t d = [.hulpverlener, .ziekenhuis] ∧
    ([Behandelplaats.ziekenhuis, .verpleeginrichting, .gehandicapteninrichting, .afdeling].all fun p => (p true).isZiekenhuis && !(p false).isZiekenhuis) = true := by
  simp [art7_462_lid1_aansprakelijk, h, Behandelplaats.isZiekenhuis]

theorem art7_462_zonderSchadeplicht (p : Behandelplaats) (b : Bool) (t : Tekortkoming) (d : Dag) (h : t.schadeplichtig d = false) : art7_462_lid1_aansprakelijk p b t d = [] := by
  simp [art7_462_lid1_aansprakelijk, h]

/-- Art. 7:463: de aansprakelijkheid van de hulpverlener, of die van het ziekenhuis van art. 7:462, "kan niet worden beperkt of uitgesloten" (lezing 2). -/
@[artikel "7:463", artikel "3:40" 2]
def art7_463_beding (beperktOfSluitUit : Bool) : Geldigheid := halfdwingend beperktOfSluitUit false

/-! ## Zonder behandelingsovereenkomst, en dwingend recht (art. 7:464 lid 1 en 7:468) -/

/-- Een bepaling van titel 7, voor zover hier van belang. `letter`: de letter achter het nummer (`some 'a'` bij 7:458a). Bij art. 405 moet het lid erbij, want alleen lid 2 is genoemd. -/
@[artikel "7:464" 1, artikel "7:468"]
structure Zorgbepaling where
  artikel : Nat
  letter : Option Char := none
  lid : Option Nat := none
  deriving DecidableEq, Repr

/-- De bepalingen die art. 7:464 lid 1 en 7:468 allebei noemen: deze afdeling (7:446 tot en met 7:468) "alsmede de artikelen 404, 405 lid 2 en 406". -/
@[artikel "7:464" 1, artikel "7:468"]
def Zorgbepaling.genoemd (z : Zorgbepaling) : Bool :=
  (decide (446 ≤ z.artikel) && decide (z.artikel ≤ 468)) || z.artikel == 404 || (z.artikel == 405 && z.lid == some 2) || z.artikel == 406

/-- Art. 7:464 lid 1: zonder behandelingsovereenkomst gelden de regels "van overeenkomstige toepassing", als de aard van de verhouding zich niet verzet. Of zij dat doet, kan per bepaling verschillen. -/
@[artikel "7:464" 1]
def Behandeling.overeenkomstig (b : Behandeling) (aardVerzetZich : Bool) : Bool :=
  b.geneeskundigBeroep && b.verrichting.geneeskunst && !b.behandelingsovereenkomst && !aardVerzetZich

/-- Art. 7:464 lid 1: geldt deze bepaling van titel 7, afdeling 1 of 5, voor de handeling? Bij een behandelingsovereenkomst rechtstreeks, want die is ook een opdracht (7:400), maar niet
7:408 lid 2 (7:460 gaat voor) en 7:464 (dat gaat over handelen zonder overeenkomst). Daarbuiten alleen de genoemde bepalingen, en bij een keuring van 7:446 lid 4 niet de bewaartermijn van 7:454 lid 3, want lid 2 onder a geeft daarvoor een eigen regel. -/
@[artikel "7:464" 1, artikel "7:464" 2]
def Behandeling.bepalingGeldt (b : Behandeling) (z : Zorgbepaling) (aardVerzetZich : Bool) : Bool :=
  (b.behandelingsovereenkomst && ((decide (400 ≤ z.artikel) && decide (z.artikel ≤ 413) && !(z.artikel == 408 && z.lid == some 2)) || (z.genoemd && z.artikel != 464))) ||
    (z.genoemd && b.overeenkomstig aardVerzetZich && !(b.keuringVoorAnder && z.artikel == 454 && z.lid != some 1 && z.lid != some 2))

/-- Art. 7:457 lid 1 geldt: rechtstreeks bij een behandelingsovereenkomst, en via art. 7:464 lid 1 ook daarbuiten. -/
@[artikel "7:457" 1, artikel "7:464" 1]
def Behandeling.geheim (b : Behandeling) (aardVerzetZich : Bool) : Bool := b.bepalingGeldt { artikel := 457, lid := some 1 } aardVerzetZich

/-- **Een keuringsarts heeft geen behandelingsovereenkomst, maar wel een geheim.** Voor het loon van 7:405 lid 1 geldt geen overeenkomstige toepassing, voor lid 2 wel. Wie geen geneeskundig beroep uitoefent, valt er
helemaal buiten. -/
theorem art7_464_keuring : let keuring : Behandeling := { keuring := some { verband := .arbeidOfWerkzaamheden } }
    keuring.behandelingsovereenkomst = false ∧ keuring.geheim false = true ∧ keuring.geheim true = false ∧
    keuring.bepalingGeldt { artikel := 405, lid := some 1 } false = false ∧ keuring.bepalingGeldt { artikel := 405, lid := some 2 } false = true ∧
    keuring.bepalingGeldt { artikel := 408 } false = false ∧ ({} : Behandeling).bepalingGeldt { artikel := 408, lid := some 1 } false = true ∧ ({} : Behandeling).bepalingGeldt { artikel := 408, lid := some 2 } false = false ∧
    ({} : Behandeling).bepalingGeldt { artikel := 425 } false = false ∧ ({} : Behandeling).bepalingGeldt { artikel := 464, lid := some 2 } false = false ∧ ({} : Behandeling).bepalingGeldt { artikel := 400 } false = true ∧
    ({} : Behandeling).bepalingGeldt { artikel := 413 } false = true ∧ ({} : Behandeling).bepalingGeldt { artikel := 399 } false = false ∧ ({} : Behandeling).bepalingGeldt { artikel := 414 } false = false ∧
    keuring.bepalingGeldt { artikel := 454 } false = false ∧ keuring.bepalingGeldt { artikel := 454, lid := some 1 } false = true ∧
    keuring.bepalingGeldt { artikel := 454, lid := some 3 } false = false ∧ keuring.bepalingGeldt { artikel := 454, lid := some 2 } false = true ∧ keuring.bepalingGeldt { artikel := 458, letter := some 'a' } false = true ∧
    ({ overeenkomst := false } : Behandeling).bepalingGeldt { artikel := 454, lid := some 3 } false = true ∧ ({ geneeskundigBeroep := false } : Behandeling).geheim false = false ∧
    ({} : Behandeling).geheim true = true := by decide

/-- **De afdeling loopt van 7:446 tot en met 7:468, met 7:404, 7:405 lid 2 en 7:406 erbij.** Het geheim is dat van art. 7:457 lid 1. -/
theorem art7_464_lid1_bepalingen (b : Behandeling) (a : Bool) :
    ((List.range 600).filter fun n => ({ artikel := n } : Zorgbepaling).genoemd) = [404, 406] ++ List.range' 446 23 ∧
    ({ artikel := 405, lid := some 2 } : Zorgbepaling).genoemd = true ∧ ({ artikel := 405, lid := some 1 } : Zorgbepaling).genoemd = false ∧
    b.geheim a = b.bepalingGeldt { artikel := 457, lid := some 1 } a := by
  refine ⟨by decide +kernel, by decide, by decide, rfl⟩

/-- Art. 7:464 lid 2 onder b, eerste zin: bij een keuring van art. 7:446 lid 4 mag de onderzochte zeggen of hij de uitslag en de gevolgtrekking wil vernemen. -/
@[artikel "7:464" 2]
def art7_464_lid2_vraagOfHijWil (b : Behandeling) : Bool := b.geneeskundigBeroep && b.verrichting.geneeskunst && b.keuringVoorAnder

/-- Art. 7:464 lid 2 onder b, tweede zin: mag de gekeurde de uitslag als eerste horen, zodat hij kan beslissen of een ander haar krijgt? Alleen als hij haar wil weten (`wilUitslag`), en niet bij een al bestaande
arbeidsverhouding of burgerrechtelijke verzekering, of een opleiding waartoe hij al is toegelaten (`bestaandeVerhouding`). -/
@[artikel "7:464" 2]
def art7_464_lid2_eersteKennis (b : Behandeling) (wilUitslag bestaandeVerhouding : Bool) : Bool := art7_464_lid2_vraagOfHijWil b && wilUitslag && !bestaandeVerhouding

/-- **Een sollicitant kan de uitslag van zijn keuring tegenhouden, een werknemer niet.** Een gewone patiënt valt niet onder lid 2. -/
theorem art7_464_sollicitant : let k : Behandeling := { keuring := some { verband := .arbeidOfWerkzaamheden } }
    art7_464_lid2_vraagOfHijWil k = true ∧ art7_464_lid2_eersteKennis k true false = true ∧ art7_464_lid2_eersteKennis k true true = false ∧
    art7_464_lid2_eersteKennis k false false = false ∧ art7_464_lid2_eersteKennis {} true false = false ∧
    art7_464_lid2_vraagOfHijWil { k with geneeskundigBeroep := false } = false := by decide

/-- Art. 7:468: van deze bepalingen "kan niet ten nadele van de patiënt worden afgeweken". Zo'n beding is vernietigbaar (art. 3:40 lid 2). -/
@[artikel "7:468", artikel "3:40" 2]
def art7_468_beding (z : Zorgbepaling) (tenNadelePatient : Bool) : Geldigheid := halfdwingend tenNadelePatient (!z.genoemd)

/-- **Een ziekenhuis kan zijn aansprakelijkheid niet wegschrijven, en geen afspraak mag de patiënt slechter maken dan deze afdeling.** Een voordeel mag wel. Wat de wet hier niet noemt, zoals het loon van 7:405
lid 1, blijft vrij. -/
theorem art7_463_468_dwingend (t : Bool) :
    art7_463_beding true = .vernietigbaar ∧ art7_463_beding false = .geldig ∧
    art7_468_beding { artikel := 448 } true = .vernietigbaar ∧ art7_468_beding { artikel := 404 } true = .vernietigbaar ∧ art7_468_beding { artikel := 406, lid := some 2 } true = .vernietigbaar ∧
    art7_468_beding { artikel := 405, lid := some 2 } true = .vernietigbaar ∧ art7_468_beding { artikel := 405, lid := some 1 } true = .geldig ∧
    art7_468_beding { artikel := 445 } true = .geldig ∧ art7_468_beding { artikel := 469 } t = .geldig ∧ (∀ z, art7_468_beding z false = .geldig) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by cases t <;> decide, fun z => by simp [art7_468_beding, halfdwingend]⟩

end Wetgeving.BurgerlijkWetboek
