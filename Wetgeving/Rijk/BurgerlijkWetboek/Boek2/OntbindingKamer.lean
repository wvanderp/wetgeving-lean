import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.OntbindingEnVereffening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Openbaarmaking

/-!
# Burgerlijk Wetboek Boek 2: ontbinding door de Kamer van Koophandel en zonder baten

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:19a lid 1 en 2: de grondslag voor ontbinding uit het handelsregister en
gegevens over de samenstelling en bereikbaarheid van het bestuur. De ingangsdag per
bestuurder berust op overlijden, onbereikbaarheid op beide adressen of het ontbreken
van een inschrijving in de basisregistratie personen. -/
@[artikel "2:19a" 1, artikel "2:19a" 2]
structure GrondenOntbindingKamer where
  vorm : Rechtsvorm
  ingeschreven : Bool
  geregistreerdeOnderneming : Bool
  geenIngeschrevenBestuurdersEnGeenOpgaveSinds : Option Dag := none
  bestuurders : List (Option Dag) := []
  verzuimOpenbaarmakingSinds : Option Dag := none
  aanmaningBelastingaangifteZonderGevolgSinds : Option Dag := none
  rechtspersoonOnbereikbaarZonderAdreswijziging : Bool := false

/-- Art. 2:19a lid 1 onder a: of het bestuur al minstens een jaar ontbreekt of
alle ingeschreven bestuurders gedurende die periode voldoen aan de uitsluitingsgronden. -/
@[artikel "2:19a" 1]
def GrondenOntbindingKamer.bestuursgebrek (g : GrondenOntbindingKamer) (d : Dag) : Bool :=
  let minstensEenJaar := fun begin_ => decide (Kalender.jarenLater begin_ 1 ≤ d)
  if g.bestuurders.isEmpty then g.geenIngeschrevenBestuurdersEnGeenOpgaveSinds.any minstensEenJaar
  else g.bestuurders.all (·.any minstensEenJaar)

/-- Art. 2:19a lid 1: welke van de vier omstandigheden zich voordoen. -/
@[artikel "2:19a" 1]
structure OmstandighedenKamer where
  bestuursgebrek : Bool
  jaarrekeningverzuim : Bool
  belastingverzuim : Bool
  onbereikbaar : Bool
  deriving DecidableEq, Repr

/-- Art. 2:19a lid 1: de omstandigheden die op dag `d` zijn gebleken. -/
@[artikel "2:19a" 1]
def GrondenOntbindingKamer.omstandigheden (g : GrondenOntbindingKamer) (d : Dag) : OmstandighedenKamer :=
  let minstensEenJaar := fun begin_ => decide (Kalender.jarenLater begin_ 1 ≤ d)
  { bestuursgebrek := g.bestuursgebrek d
    jaarrekeningverzuim := g.verzuimOpenbaarmakingSinds.any minstensEenJaar
    belastingverzuim := g.aanmaningBelastingaangifteZonderGevolgSinds.any minstensEenJaar
    onbereikbaar := g.rechtspersoonOnbereikbaarZonderAdreswijziging }

/-- "de omstandigheden, bedoeld in lid 1, onder a en d" doen zich allebei voor (art. 2:19a lid 2, 3 en 5). -/
@[artikel "2:19a" 2, artikel "2:19a" 3, artikel "2:19a" 5]
def OmstandighedenKamer.aEnD (o : OmstandighedenKamer) : Bool := o.bestuursgebrek && o.onbereikbaar

/-- De omstandigheden die zich in beide standen voordoen. -/
def OmstandighedenKamer.inBeide (o p : OmstandighedenKamer) : OmstandighedenKamer :=
  ⟨o.bestuursgebrek && p.bestuursgebrek, o.jaarrekeningverzuim && p.jaarrekeningverzuim,
    o.belastingverzuim && p.belastingverzuim, o.onbereikbaar && p.onbereikbaar⟩

/-- Art. 2:19a lid 1 en 2: een ingeschreven vereniging of stichting zonder
geregistreerde onderneming valt onder lid 2. Daar moeten juist het bestuursgebrek
en de onbereikbaarheid samen bestaan. In de overige genoemde gevallen volstaan
twee van de vier omstandigheden. -/
@[artikel "2:19a" 1, artikel "2:19a" 2]
def GrondenOntbindingKamer.genoeg (g : GrondenOntbindingKamer) (o : OmstandighedenKamer) : Bool :=
  let zonderOnderneming := ([Rechtsvorm.vereniging, .stichting]).contains g.vorm && !g.geregistreerdeOnderneming
  art2_3_rechtspersoon g.vorm && g.ingeschreven && (if zonderOnderneming then o.aEnD else
    decide (2 ≤ [o.bestuursgebrek, o.jaarrekeningverzuim, o.belastingverzuim, o.onbereikbaar].count true))

/-- Art. 2:19a lid 1 en 2: de rechtspersoon komt op dag `d` voor ontbinding door de Kamer in aanmerking. -/
@[artikel "2:19a" 1, artikel "2:19a" 2]
def GrondenOntbindingKamer.voldaan (g : GrondenOntbindingKamer) (d : Dag) : Bool := g.genoeg (g.omstandigheden d)

vereist AlgemeneWetInzakeRijksbelastingen art "9" lid 3 voor GrondenOntbindingKamer.voldaan omdat
  "art. 2:19a lid 1 onder c: aangifte vennootschapsbelasting na aanmaning"

/-- Art. 2:19a lid 3 en 4: de Kamer "ontbindt" de rechtspersoon, en heeft daarin geen keus. Het voornemen is aangetekend met de gronden
aan rechtspersoon en ingeschreven bestuurders gestuurd en in het register ingeschreven. Doen onder a en d zich voor, dan is het ook in de
Staatscourant gepubliceerd. Daarna zijn acht weken verlopen. De tekst telt ze "na de dagtekening van de aangetekende brief of de publicatie";
gekozen is de laatste van de twee als beide nodig zijn, zodat iedereen acht weken heeft. Andere lezing: een van beide is genoeg.
`g`: de gronden van het voornemen; `gebleken`: de stand die "voordien is gebleken", gelezen als voor de beschikking (andere lezing: binnen
de acht weken). Doen de gronden van het voornemen zich "niet of niet meer" voor en blijven er te weinig over, dan volgt geen ontbinding;
een nieuwe grond vraagt een nieuw voornemen. Of lid 1 of lid 2 geldt, volgt uit de laatste stand: wie is uitgeschreven, wordt niet meer
ontbonden, en een stichting die geen onderneming meer drijft, valt onder lid 2. -/
@[artikel "2:19a" 3, artikel "2:19a" 4]
def GrondenOntbindingKamer.moetOntbinden (g gebleken : GrondenOntbindingKamer)
    (dagtekening : Dag) (briefAangetekendMetGronden inRegister : Bool)
    (voornemenInStaatscourant : Option Dag) (d : Dag) : Bool :=
  let toen := g.omstandigheden dagtekening
  let begin_ := if toen.aEnD then voornemenInStaatscourant.map (max dagtekening) else some dagtekening
  let wachten := begin_.bind fun begin_ => AlgemeneTermijnenwet.einddag begin_ (.weken 8)
  g.genoeg toen && gebleken.genoeg (toen.inBeide (gebleken.omstandigheden d)) && briefAangetekendMetGronden && inRegister &&
    wachten.any (· < d)

/-- Hoe de Kamer de ontbinding bekendmaakt (art. 2:19a lid 5 en 6). -/
@[artikel "2:19a" 5, artikel "2:19a" 6]
inductive BekendmakingKamer where
  | aanRechtspersoonEnBestuurders | staatscourant
  deriving DecidableEq, Repr

/-- Art. 2:19a lid 5 en 6: de beschikking gaat naar de rechtspersoon en de ingeschreven bestuurders, "tenzij de omstandigheden, bedoeld in
lid 1, onder a en d, zich voordoen". In de Staatscourant komt de ontbinding altijd. -/
@[artikel "2:19a" 5, artikel "2:19a" 6]
def OmstandighedenKamer.bekendmaking (o : OmstandighedenKamer) : List BekendmakingKamer :=
  (if o.aEnD then [] else [.aanRechtspersoonEnBestuurders]) ++ [.staatscourant]

/-- Art. 2:19a lid 3, vierde zin, en lid 6: de kosten van een publicatie in de Staatscourant komen uit het vermogen van de rechtspersoon, en
voor het deel dat daaruit niet kan worden voldaan ten laste van de minister. Uitkomst: (rechtspersoon, minister). -/
@[artikel "2:19a" 3, artikel "2:19a" 6]
def art2_19a_publicatiekosten (kosten vermogen : Nat) : Nat × Nat := (min kosten vermogen, kosten - vermogen)

/-- **Wie voor de beschikking alsnog zijn jaarrekening deponeert, wordt niet ontbonden**, en een ander verzuim dat er intussen bij kwam,
helpt de Kamer niet: dat stond niet in het voornemen. Blijven er twee van de aangekondigde gronden over, dan moet zij ontbinden. Wie
bereikbaar is, krijgt de beschikking zelf; de Staatscourant meldt haar altijd, zo nodig op kosten van de minister. -/
theorem art2_19a_alsnogHersteld :
    let brief := Datum.nr ⟨2026, 9, 10⟩
    let sinds := some (Datum.nr ⟨2025, 9, 10⟩)
    let na := Datum.nr ⟨2026, 11, 13⟩
    let g : GrondenOntbindingKamer :=
      { vorm := .beslotenVennootschap, ingeschreven := true, geregistreerdeOnderneming := true, bestuurders := [none],
        verzuimOpenbaarmakingSinds := sinds, rechtspersoonOnbereikbaarZonderAdreswijziging := true }
    let hersteld := { g with verzuimOpenbaarmakingSinds := none }
    let drie := { g with aanmaningBelastingaangifteZonderGevolgSinds := sinds }
    g.moetOntbinden g brief true true none na = true ∧ g.moetOntbinden hersteld brief true true none na = false ∧
    g.moetOntbinden { hersteld with aanmaningBelastingaangifteZonderGevolgSinds := sinds } brief true true none na = false ∧
    drie.moetOntbinden { drie with verzuimOpenbaarmakingSinds := none } brief true true none na = true ∧
    g.moetOntbinden g brief true true none (Datum.nr ⟨2026, 11, 5⟩) = false ∧
    g.moetOntbinden g brief false true none na = false ∧ g.moetOntbinden g brief true false none na = false ∧
    (g.omstandigheden na).bekendmaking = [.aanRechtspersoonEnBestuurders, .staatscourant] ∧
    (({ g with bestuurders := [sinds] } : GrondenOntbindingKamer).omstandigheden na).bekendmaking = [.staatscourant] ∧
    art2_19a_publicatiekosten 100 30 = (30, 70) ∧ art2_19a_publicatiekosten 100 500 = (100, 0) := by decide +kernel

/-- Art. 2:19a lid 7: als er baten zijn en art. 2:23 geen vereffenaar oplevert,
vereffent de Kamer, tenzij op haar verzoek al een andere vereffenaar is aangewezen. -/
@[artikel "2:19a" 7]
def art2_19a_vereffentKamer (baten : Bool) (doorRechter volgensStatuten bestuurders : List Nat) : Bool :=
  baten && (art2_23_vereffenaars false doorRechter volgensStatuten bestuurders).isEmpty

/-- Art. 2:19a lid 8: hoe het staat met een beroep bij het College van Beroep voor het bedrijfsleven. -/
@[artikel "2:19a" 8]
inductive BeroepsstandKamer where
  | geenBeroep | ingesteld
  /-- `vernietigd`: de beslissing strekt tot vernietiging van de beschikking. -/
  | beslist (vernietigd : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:19a lid 8: wat de Kamer bekendmaakt. Uitkomst: (beroep in het register, beslissing in het register, vernietiging in de
Staatscourant). -/
@[artikel "2:19a" 8]
def BeroepsstandKamer.kennisgeving : BeroepsstandKamer → Bool × Bool × Bool
  | .geenBeroep => (false, false, false)
  | .ingesteld => (true, false, false)
  | .beslist vernietigd => (true, true, vernietigd)

/-- Art. 2:19a lid 8, laatste zin: na vernietiging van de beschikking is er een verlengingsgrond als in art. 3:320 voor "het tijdvak waarin de
rechtspersoon na de beschikking tot ontbinding had opgehouden te bestaan". `ophouden`: de dag waarop hij ophield; `none`: er waren baten
en hij bleef tijdens de vereffening bestaan. Zonder vernietiging herleeft hij niet door het beroep. -/
@[artikel "2:19a" 8]
def BeroepsstandKamer.verlenging (b : BeroepsstandKamer) (ophouden : Option Dag) (herleven : Dag) : Option Verlenging :=
  match b with
  | .beslist true => ophouden.map (art2_23c_verjaring · (some herleven))
  | _ => none

/-- **Verliest de rechtspersoon het beroep, dan meldt alleen het register dat; wint hij, dan ook de Staatscourant.** -/
theorem art2_19a_beroepKennisgeving : BeroepsstandKamer.ingesteld.kennisgeving = (true, false, false) ∧
    (BeroepsstandKamer.beslist false).kennisgeving = (true, true, false) ∧
    (BeroepsstandKamer.beslist true).kennisgeving = (true, true, true) ∧
    BeroepsstandKamer.geenBeroep.kennisgeving = (false, false, false) := by decide

/-- Een stichting zonder geregistreerde onderneming kan bij een ontbrekend bestuur
en een ontbrekende jaarrekening niet worden ontbonden zolang zij bereikbaar blijft.
Met baten en zonder andere vereffenaar neemt de Kamer de vereffening op zich. -/
theorem art2_19a_zonderOnderneming :
    let d := Datum.nr ⟨2026, 12, 1⟩
    let g : GrondenOntbindingKamer :=
      { vorm := .stichting, ingeschreven := true, geregistreerdeOnderneming := false,
        geenIngeschrevenBestuurdersEnGeenOpgaveSinds := some (Datum.nr ⟨2025, 12, 1⟩),
        verzuimOpenbaarmakingSinds := some (Datum.nr ⟨2025, 12, 1⟩) }
    g.voldaan d = false ∧
    ({ g with rechtspersoonOnbereikbaarZonderAdreswijziging := true } : GrondenOntbindingKamer).voldaan d = true ∧
    art2_19a_vereffentKamer true [] [] [] = true ∧ art2_19a_vereffentKamer true [] [1] [] = false := by decide +kernel

/-- Art. 2:19b lid 1: stukken voor de deponering na ontbinding door besluit,
zonder baten. De jaarrekening die al gepubliceerd moest zijn omvat waar vereist
ook de accountantsverklaring. -/
@[artikel "2:19b" 1]
inductive StukNaOntbinding where
  | balansEnStaatBatenLasten
  | balansEnStaatVorigBoekjaar
  | redenenGeenBaten
  | tegeldemakingEnVerdeling
  | redenenOnbetaaldeSchuldeisers
  | oudeJaarrekening (boekjaar : Nat)
  | oudeAccountantsverklaring (boekjaar : Nat)
  deriving DecidableEq, Repr

/-- Een boekjaar voor dat van de ontbinding (art. 2:19b lid 1 onder c). -/
@[artikel "2:19b" 1]
structure OudBoekjaar where
  boekjaar : Nat
  einde : Dag
  grootte : Grootte
  /-- De jaarrekening is al openbaar gemaakt. -/
  openbaar : Bool := false
  /-- De minister verleende ontheffing; dan geldt art. 2:394 lid 3 niet (art. 2:394 lid 5). -/
  ontheffing : Bool := false
  /-- De rechtspersoon gebruikt de groepsvrijstelling van art. 2:403 lid 1; dan geldt art. 2:394 niet (lid 3). -/
  groepsvrijstelling : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:19b lid 1 onder c: de jaarrekening hoort bij de deponering als er "op grond van artikel 394 lid 3 … een plicht tot
openbaarmaking bestaat waar nog niet aan is voldaan": titel 9 geldt, er is geen vrijstelling en de twaalf maanden zijn verstreken. De
accountantsverklaring hoort erbij als art. 2:393 controle eist. -/
@[artikel "2:19b" 1]
def OudBoekjaar.stukken (b : OudBoekjaar) (ontbonden : Dag) (feiten : Ondernemingsfeiten) (vorm : Rechtsvorm) :
    List StukNaOntbinding :=
  if art2_360_titel9 feiten vorm && !b.ontheffing && art2_403_lid3_geldt b.groepsvrijstelling 394 && !b.openbaar &&
      decide (art2_394_uiterlijk b.einde none < ontbonden) then
    .oudeJaarrekening b.boekjaar ::
      (if art2_393_controleplicht feiten vorm b.grootte then [.oudeAccountantsverklaring b.boekjaar] else [])
  else []

/-- Art. 2:19b lid 1 en 2: bij beëindiging zonder baten direct na ontbinding door
besluit deponeert het bestuur binnen veertien dagen, met de stukken over `oudeJaren`, en deelt het dat "onverwijld nadat deze
deponeringen zijn gedaan" schriftelijk mee aan de schuldeisers. Een mededeling zonder deponering telt niet.
Uitkomst: (lid 1 nageleefd, lid 2 nageleefd). -/
@[artikel "2:19b" 1, artikel "2:19b" 2]
def art2_19b_nageleefd (vorm : Rechtsvorm) (feiten : Ondernemingsfeiten) (grond : OntbindingsgrondRechtspersoon)
    (ontbonden : Dag) (hadBaten vorigJaarGepubliceerd verkochtEnVerdeeld onbetaald : Bool)
    (oudeJaren : List OudBoekjaar) (gedeponeerdeStukken : List StukNaOntbinding)
    (gedeponeerd : Option Dag) (schriftelijkOnverwijldGemeld : Bool) : Bool × Bool :=
  let geldt := match grond with
    | .besluit .. => grond.geldt vorm && !hadBaten
    | _ => false
  let nodig := [StukNaOntbinding.balansEnStaatBatenLasten, .redenenGeenBaten] ++
    (if vorigJaarGepubliceerd then [] else [.balansEnStaatVorigBoekjaar]) ++
    (if verkochtEnVerdeeld then [.tegeldemakingEnVerdeling] else []) ++
    (if onbetaald then [.redenenOnbetaaldeSchuldeisers] else []) ++ oudeJaren.flatMap (·.stukken ontbonden feiten vorm)
  let tijdig := gedeponeerd.any (fun d => decide (ontbonden ≤ d) &&
    (AlgemeneTermijnenwet.einddag ontbonden (.dagen 14)).all (d ≤ ·))
  (!geldt || (tijdig && nodig.all gedeponeerdeStukken.contains),
    !geldt || (gedeponeerd.isSome && schriftelijkOnverwijldGemeld))

/-- Bij beëindiging zonder baten moet het bestuur de redenen voor onbetaalde
schuldeisers deponeren en de schuldeisers schriftelijk berichten. Bij vereffening
met baten geldt die bijzondere plicht niet. -/
theorem art2_19b_onbetaald :
    let basis := [StukNaOntbinding.balansEnStaatBatenLasten, .redenenGeenBaten]
    let d := Datum.nr ⟨2026, 12, 16⟩
    let grond := OntbindingsgrondRechtspersoon.besluit .algemeneVergadering none {}
    let na (hadBaten : Bool) := art2_19b_nageleefd .beslotenVennootschap {} grond d hadBaten true false true []
    na false basis (some d) false = (false, false) ∧
    na false (basis ++ [.redenenOnbetaaldeSchuldeisers]) (some d) true = (true, true) ∧
    na false [] none true = (false, false) ∧ na true [] none false = (true, true) := by decide +kernel

/-- **Een bv die nog jaarrekeningen schuldig is, moet die alsnog deponeren, een kleine stichting zonder jaarrekeningplicht niet.** -/
theorem art2_19b_oudeJaren :
    let d := Datum.nr ⟨2026, 12, 16⟩
    let jaar : OudBoekjaar := { boekjaar := 2024, einde := Datum.nr ⟨2024, 12, 31⟩, grootte := .klein }
    let basis := [StukNaOntbinding.balansEnStaatBatenLasten, .redenenGeenBaten]
    let na (vorm : Rechtsvorm) (door : Ontbindingsorgaan) (stukken : List StukNaOntbinding) :=
      art2_19b_nageleefd vorm {} (.besluit door none {}) d false true false false [jaar] stukken (some d) true
    na .beslotenVennootschap .algemeneVergadering basis = (false, true) ∧
    na .beslotenVennootschap .algemeneVergadering (basis ++ [.oudeJaarrekening 2024]) = (true, true) ∧
    na .stichting .bestuur basis = (true, true) ∧
    ({ jaar with ontheffing := true } : OudBoekjaar).stukken d {} .beslotenVennootschap = [] ∧
    ({ jaar with groepsvrijstelling := true } : OudBoekjaar).stukken d {} .beslotenVennootschap = [] := by decide +kernel

/-- Wie iemand bij de ontbonden rechtspersoon was (art. 2:19c lid 1 en 2). -/
@[artikel "2:19c" 1, artikel "2:19c" 2]
inductive RolBijOntbonden where
  | bestuurder
  /-- "de gewezen bestuurder daaronder begrepen". -/
  | gewezenBestuurder
  /-- Art. 106d lid 1 Faillissementswet: hij bepaalde het beleid mede "als ware hij bestuurder". -/
  | beleidsbepaler
  /-- Ook een niet uitvoerende bestuurder: art. 106d lid 2 Faillissementswet stelt hem gelijk met een commissaris. -/
  | ander
  deriving DecidableEq, Repr

/-- Het soort geval waarbij iemand eerder betrokken was (art. 2:19c lid 1 onder c). -/
@[artikel "2:19c" 1]
inductive EerderGeval where
  | faillissementRechtspersoon
  /-- Een ontbinding volgens art. 2:19 lid 1 onder a of e, meteen geëindigd zonder baten, met onbetaalde schuldeisers. -/
  | beeindigingAlsInAanhef
  | andere
  deriving DecidableEq, Repr

/-- Art. 2:19c lid 1 onder c: een eerder geval waarbij de bestuurder betrokken was. -/
@[artikel "2:19c" 1]
structure EerdereBetrokkenheid where
  geval : EerderGeval
  op : Dag
  /-- "hetzij als zodanig, hetzij als natuurlijke persoon handelend in de uitoefening van een beroep of bedrijf". -/
  alsBestuurderOfInBeroepOfBedrijf : Bool := true
  /-- Hem treft daarvan "een persoonlijk verwijt" (oordeel van de rechter). -/
  persoonlijkVerwijt : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:19c lid 1 onder c: het geval telt: een faillissement of een beëindiging als in de aanhef, "in de twee daaraan voorafgaande
jaren", dus voor deze ontbinding, met een persoonlijk verwijt. -/
@[artikel "2:19c" 1]
def EerdereBetrokkenheid.telt (e : EerdereBetrokkenheid) (ontbonden : Dag) : Bool :=
  e.geval != .andere && e.alsBestuurderOfInBeroepOfBedrijf && e.persoonlijkVerwijt &&
    decide (e.op < ontbonden) && decide (ontbonden ≤ Kalender.jarenLater e.op 2)

/-- Art. 2:19c lid 1 en 3: de rechtbank kan op verzoek van het OM een
bestuursverbod opleggen bij onmiddellijke beëindiging met onbetaalde schuldeisers.
Ontbinding door de Kamer mede wegens overlijden van de bestuurder is uitgezonderd. `deponeringNageleefd`:
de eerste uitkomst van `art2_19b_nageleefd`, die alleen bij ontbinding door besluit telt. -/
@[artikel "2:19c" 1, artikel "2:19c" 3]
def art2_19c_bestuursverbodMogelijk (rol : RolBijOntbonden) (vorm : Rechtsvorm) (grond : OntbindingsgrondRechtspersoon)
    (ontbonden : Dag) (baten onbetaald verzoekOM overledenAlsOntbindingsgrond deponeringNageleefd
    doelbewustAanmerkelijkBenadeeld : Bool) (eerder : List EerdereBetrokkenheid) : Bool :=
  let extraGrond := match grond with
    | .besluit .. => some (!deponeringNageleefd)
    | .beschikkingKamerVanKoophandel _ => if overledenAlsOntbindingsgrond then none else some false
    | _ => none
  rol != .ander && grond.geldt vorm && !baten && onbetaald && verzoekOM && extraGrond.any
    (fun nietGedeponeerd => nietGedeponeerd || doelbewustAanmerkelijkBenadeeld ||
      decide (2 ≤ (eerder.filter (·.telt ontbonden)).length))

/-- Art. 2:19c lid 2: welke leden van art. 106b, 106c en 106d van de Faillissementswet overeenkomstig gelden: alle, behalve art. 106b lid 5
over de dwangsom. -/
@[artikel "2:19c" 2]
def art2_19c_lid2_geldt (artikel : String) (lid : Nat) : Bool :=
  (artikel == "106b" && [1, 2, 3, 4, 6].contains lid) || (artikel == "106c" && [1, 2, 3, 4, 5, 6].contains lid) ||
    (artikel == "106d" && [1, 2].contains lid)

/-- Art. 2:19c lid 2 met art. 106b lid 1 Faillissementswet: op deze dag kan de bestuurder niet worden benoemd tot bestuurder of commissaris van een
rechtspersoon uit art. 2:3; zo'n benoeming is nietig. Het verbod duurt vijf jaar vanaf het gewijsde "of zoveel korter als in de uitspraak is
bepaald" (`korterTot`: de laatste dag volgens de uitspraak). -/
@[artikel "2:19c" 2]
def art2_19c_benoemingNietig (onherroepelijk korterTot : Option Dag) (vorm : Rechtsvorm) (op : Dag) : Bool :=
  art2_3_rechtspersoon vorm && onherroepelijk.any fun d => decide (d ≤ op) && decide (op ≤ Kalender.jarenLater d 5) &&
    korterTot.all (op ≤ ·)

vereist Faillissementswet art "106b" voor art2_19c_bestuursverbodMogelijk omdat
  "art. 2:19c lid 2: toepassing behalve het vijfde lid"
vereist Faillissementswet art "106c" voor art2_19c_bestuursverbodMogelijk omdat
  "art. 2:19c lid 2: overeenkomstige toepassing"
vereist Faillissementswet art "106d" voor art2_19c_bestuursverbodMogelijk omdat
  "art. 2:19c lid 2: overeenkomstige toepassing"

vereist Faillissementswet art "106b" lid 1 voor art2_19c_benoemingNietig omdat
  "art. 2:19c lid 2: duur van het verbod en nietige benoeming"

/-- Twee eerdere gevallen dragen het verbod alleen bij persoonlijk verwijt en binnen twee jaar voor de ontbinding.
Het ontbreken van de vereiste stukken kan bij ontbinding door besluit zelfstandig
een grond zijn, bij ontbinding door de Kamer niet. Bij ontbinding mede wegens overlijden geldt de uitzondering. -/
theorem art2_19c_gronden :
    let d := Datum.nr ⟨2026, 12, 16⟩
    let besluit := OntbindingsgrondRechtspersoon.besluit .algemeneVergadering none {}
    let kamer := OntbindingsgrondRechtspersoon.beschikkingKamerVanKoophandel true
    let faillissement : EerdereBetrokkenheid := { geval := .faillissementRechtspersoon, op := Datum.nr ⟨2024, 12, 16⟩ }
    let beeindiging : EerdereBetrokkenheid := { geval := .beeindigingAlsInAanhef, op := d - 1 }
    let kan (g : OntbindingsgrondRechtspersoon) (overleden nageleefd benadeeld : Bool) (l : List EerdereBetrokkenheid) :=
      art2_19c_bestuursverbodMogelijk .gewezenBestuurder .beslotenVennootschap g d false true true overleden nageleefd benadeeld l
    kan besluit false false false [] = true ∧ kan besluit false true false [] = false ∧
    kan kamer false false false [] = false ∧ kan kamer false false true [] = true ∧ kan kamer true false true [] = false ∧
    kan besluit false true false [faillissement, beeindiging] = true ∧ kan besluit false true false [faillissement] = false ∧
    kan besluit false true false [{ faillissement with op := faillissement.op - 1 }, beeindiging] = false ∧
    kan besluit false true false [faillissement, { beeindiging with op := d }] = false ∧
    kan besluit false true false [faillissement, { beeindiging with persoonlijkVerwijt := false }] = false ∧
    kan besluit false true false [faillissement, { beeindiging with geval := .andere }] = false ∧
    art2_19c_bestuursverbodMogelijk .ander .beslotenVennootschap besluit d false true true false false true [] = false ∧
    art2_19c_bestuursverbodMogelijk .beleidsbepaler .beslotenVennootschap besluit d false true true false false true [] = true ∧
    art2_19c_bestuursverbodMogelijk .bestuurder .beslotenVennootschap besluit d false true false false false true [] = false := by
  decide +kernel

/-- **Het verbod duurt hooguit vijf jaar en een dwangsom hoort er niet bij.** De rechter kan een kortere duur bepalen, geen langere. -/
theorem art2_19c_duur :
    let d := Datum.nr ⟨2026, 12, 16⟩
    let nietig (korterTot : Option Dag) := art2_19c_benoemingNietig (some d) korterTot .stichting
    nietig none (Datum.nr ⟨2031, 12, 16⟩) = true ∧ nietig none (Datum.nr ⟨2031, 12, 17⟩) = false ∧ nietig none (d - 1) = false ∧
    nietig (some (Datum.nr ⟨2028, 6, 30⟩)) (Datum.nr ⟨2028, 6, 30⟩) = true ∧
    nietig (some (Datum.nr ⟨2028, 6, 30⟩)) (Datum.nr ⟨2028, 7, 1⟩) = false ∧
    nietig (some (Datum.nr ⟨2040, 1, 1⟩)) (Datum.nr ⟨2031, 12, 17⟩) = false ∧
    art2_19c_benoemingNietig none none .stichting d = false ∧ art2_19c_benoemingNietig (some d) none .personenvennootschap d = false ∧
    art2_19c_lid2_geldt "106b" 5 = false ∧ art2_19c_lid2_geldt "106b" 6 = true ∧ art2_19c_lid2_geldt "106c" 5 = true ∧
    art2_19c_lid2_geldt "106d" 2 = true ∧ art2_19c_lid2_geldt "106a" 1 = false := by decide +kernel

/-- **Wie intussen uit het register is geschreven, wordt niet meer ontbonden.** Een stichting die haar onderneming heeft gestaakt, valt onder lid 2, en
daar is een jaarrekeningverzuim geen grond meer. Begint zij er juist een, dan blijven onder a en d twee gronden van lid 1. -/
theorem art2_19a_intussenGewijzigd :
    let brief := Datum.nr ⟨2026, 9, 10⟩
    let na := Datum.nr ⟨2026, 11, 13⟩
    let sinds := some (Datum.nr ⟨2025, 9, 10⟩)
    let ab : GrondenOntbindingKamer :=
      { vorm := .stichting, ingeschreven := true, geregistreerdeOnderneming := true, bestuurders := [sinds],
        verzuimOpenbaarmakingSinds := sinds }
    let ad := { ab with geregistreerdeOnderneming := false, rechtspersoonOnbereikbaarZonderAdreswijziging := true }
    ab.moetOntbinden ab brief true true none na = true ∧
    ab.moetOntbinden { ab with ingeschreven := false } brief true true none na = false ∧
    ab.moetOntbinden { ab with geregistreerdeOnderneming := false } brief true true none na = false ∧
    ad.moetOntbinden { ad with geregistreerdeOnderneming := true } brief true true (some brief) na = true := by decide +kernel

/-- Bij de dubbele bestuurs- en adresgrond telt de datum van publicatie.
Een eerdere brief brengt de acht weken niet eerder tot een einde, en een eerdere publicatie
ook niet: zonder brief kan de Kamer niet ontbinden, hoe lang het voornemen ook al in de Staatscourant staat. -/
theorem art2_19a_publicatietermijn :
    let k := Datum.nr ⟨2026, 9, 10⟩
    let pub := Datum.nr ⟨2026, 9, 17⟩
    let g : GrondenOntbindingKamer :=
      { vorm := .stichting, ingeschreven := true, geregistreerdeOnderneming := false,
        geenIngeschrevenBestuurdersEnGeenOpgaveSinds := some (Datum.nr ⟨2025, 9, 10⟩),
        rechtspersoonOnbereikbaarZonderAdreswijziging := true }
    g.moetOntbinden g k true true none (Datum.nr ⟨2026, 11, 13⟩) = false ∧
    g.moetOntbinden g k true true (some pub) (Datum.nr ⟨2026, 11, 6⟩) = false ∧
    g.moetOntbinden g k true true (some pub) (Datum.nr ⟨2026, 11, 13⟩) = true ∧
    g.moetOntbinden g pub true true (some k) (Datum.nr ⟨2026, 11, 6⟩) = false ∧
    g.moetOntbinden g pub true true (some k) (Datum.nr ⟨2026, 11, 13⟩) = true ∧
    g.moetOntbinden g (Datum.nr ⟨2026, 11, 20⟩) true true (some k) (Datum.nr ⟨2026, 11, 13⟩) = false := by decide +kernel

/-- Art. 2:19a lid 8, laatste zin: bij vernietiging van de ontbinding door de Kamer blijft bij herleving de
termijn van art. 3:320 behouden voor de periode waarin de rechtspersoon niet bestond. Blijft de ontbinding in stand, dan niet. -/
theorem art2_19a_beroepEnVerjaring (ophouden herleven einde : Dag) (h : ophouden ≤ einde)
    (ht : einde ≤ Kalender.maandenLater herleven 6) :
    (((BeroepsstandKamer.beslist true).verlenging (some ophouden) herleven).bind (·.verleng einde)) =
      some (Kalender.maandenLater herleven 6) ∧
    (BeroepsstandKamer.beslist true).verlenging none herleven = none ∧
    (BeroepsstandKamer.beslist false).verlenging (some ophouden) herleven = none ∧
    BeroepsstandKamer.ingesteld.verlenging (some ophouden) herleven = none :=
  ⟨art2_23c_verlengd ophouden herleven einde h ht, rfl, rfl, rfl⟩

/-- De ontbrekende oudere jaarrekening hoort bij beëindiging zonder baten bij
de deponering na afloop van de twaalf maanden. Bij de controleplicht uit art. 2:393
wordt ook de ontbrekende verklaring toegevoegd. Loopt de termijn nog, dan hoeft het niet. -/
theorem art2_19b_verstrekenJaar :
    let ontbonden := Datum.nr ⟨2026, 1, 1⟩
    let jaar : OudBoekjaar := { boekjaar := 2024, einde := Datum.nr ⟨2024, 12, 31⟩, grootte := .groot }
    let bv (b : OudBoekjaar) := b.stukken ontbonden {} .beslotenVennootschap
    bv jaar = [.oudeJaarrekening 2024, .oudeAccountantsverklaring 2024] ∧ bv { jaar with openbaar := true } = [] ∧
    bv { jaar with grootte := .klein } = [.oudeJaarrekening 2024] ∧ bv { jaar with einde := Datum.nr ⟨2025, 6, 30⟩ } = [] ∧
    jaar.stukken ontbonden {} .stichting = [] := by decide +kernel

/-! ## Grenzen -/

/-- **Eén bereikbare bestuurder redt de rechtspersoon van onderdeel a**, en zonder bestuurders telt pas een jaar leegstand. Een nv zonder
ingeschreven onderneming valt gewoon onder lid 1. Komt een grond pas na het voornemen op, dan telt hij niet mee. -/
theorem art2_19a_grenzen :
    let d := Datum.nr ⟨2026, 9, 10⟩
    let na := Datum.nr ⟨2026, 11, 13⟩
    let sinds := some (Datum.nr ⟨2025, 9, 10⟩)
    let g : GrondenOntbindingKamer := { vorm := .naamlozeVennootschap, ingeschreven := true, geregistreerdeOnderneming := false }
    let bc := { g with bestuurders := [none], verzuimOpenbaarmakingSinds := sinds, aanmaningBelastingaangifteZonderGevolgSinds := sinds }
    let alleenC := { bc with verzuimOpenbaarmakingSinds := none }
    g.bestuursgebrek d = false ∧ ({ g with bestuurders := [sinds, none] } : GrondenOntbindingKamer).bestuursgebrek d = false ∧
    ({ g with bestuurders := [sinds, sinds] } : GrondenOntbindingKamer).bestuursgebrek d = true ∧ bc.voldaan d = true ∧
    bc.moetOntbinden { alleenC with bestuurders := [sinds] } d true true none na = false ∧
    bc.moetOntbinden { alleenC with rechtspersoonOnbereikbaarZonderAdreswijziging := true } d true true none na = false := by
  decide +kernel

/-- **Veertien dagen is veertien dagen**: op 30 december mag het nog na een ontbinding op 16 december, een dag later niet, en vooraf deponeren telt niet.
Bij ontbinding door de rechter geldt art. 2:19b niet. Een jaarrekening die op de dag van de ontbinding nog op tijd openbaar kan worden, hoort er
niet bij. -/
theorem art2_19b_grenzen :
    let d := Datum.nr ⟨2026, 12, 16⟩
    let stukken := [StukNaOntbinding.balansEnStaatBatenLasten, .redenenGeenBaten]
    let na (g : OntbindingsgrondRechtspersoon) (op : Option Dag) :=
      art2_19b_nageleefd .beslotenVennootschap {} g d false true false false [] stukken op true
    let besluit := OntbindingsgrondRechtspersoon.besluit .algemeneVergadering none {}
    let jaar : OudBoekjaar := { boekjaar := 2024, einde := Datum.nr ⟨2024, 12, 31⟩, grootte := .klein }
    na besluit (some (d + 14)) = (true, true) ∧ na besluit (some (d + 15)) = (false, true) ∧ na besluit (some (d - 1)) = (false, true) ∧
    na besluit none = (false, false) ∧ na (.rechterlijkeUitspraak true) none = (true, true) ∧
    jaar.stukken (Datum.nr ⟨2025, 12, 31⟩) {} .beslotenVennootschap = [] := by decide +kernel

/-- Art. 2:19c lid 2: van art. 106b gelden alle leden behalve het vijfde, van art. 106c en 106d alle. Het verbod werkt vanaf de dag van het gewijsde. -/
theorem art2_19c_lid2_leden (d : Dag) :
    (List.range 9).filter (art2_19c_lid2_geldt "106b") = [1, 2, 3, 4, 6] ∧
    (List.range 9).filter (art2_19c_lid2_geldt "106c") = [1, 2, 3, 4, 5, 6] ∧
    (List.range 9).filter (art2_19c_lid2_geldt "106d") = [1, 2] ∧
    art2_19c_benoemingNietig (some (Datum.nr ⟨2026, 12, 16⟩)) none .stichting (Datum.nr ⟨2026, 12, 16⟩) = true ∧
    art2_19c_benoemingNietig none none .stichting d = false := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, rfl⟩

end Wetgeving.BurgerlijkWetboek
