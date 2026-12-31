import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Bestuurstaken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Cooperatie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Structuurregime

/-!
# Burgerlijk Wetboek Boek 2, titel 3 afdeling 2: commissarissen bij de grote coöperatie (art. 2:63d–2:63k)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Art. 2:63a–2:63c, 2:63e, 2:63h lid 1, 2:63i en de lijst van 2:63j staan in `Boek2/Structuurregime.lean`, omdat titel 4 en 5 er hetzelfde over zeggen. Art. 2:63k is nog niet in werking.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Vrijstelling en ontheffing (art. 2:63d) -/

/-- Een coöperatie of onderlinge die vooral andere bedrijven beheert. -/
@[artikel "2:63d" 1]
structure Beheercooperatie where
  /-- Haar werk beperkt zich "uitsluitend of nagenoeg uitsluitend" tot beheer en financiering van afhankelijke maatschappijen en deelnemingen. -/
  alleenBeheerEnFinanciering : Bool
  /-- De werknemers van de Nederlandse afhankelijke maatschappijen zijn vertegenwoordigd in een ondernemingsraad met de bevoegdheden van art. 2:158 en 2:268. -/
  werknemersVertegenwoordigd : Bool
  deriving DecidableEq, Repr

/-- Art. 2:63d lid 1: art. 2:63f–2:63j gelden niet. -/
@[artikel "2:63d" 1]
def Beheercooperatie.vrijgesteld (b : Beheercooperatie) : Bool := b.alleenBeheerEnFinanciering && b.werknemersVertegenwoordigd

/-- Art. 2:63d lid 2 en 2:156: de minister kan ontheffing geven van een of meer artikelen, op verzoek en "gehoord de Sociaal-Economische Raad". Uitkomst: de artikelen die nog
gelden. `binnenBeperkingen`: het geval valt binnen de beperkingen waaronder de ontheffing is verleend; daarbuiten werkt zij niet. Is de raad niet gehoord, dan is de ontheffing hier niet verleend. -/
@[artikel "2:63d" 2, artikel "2:156"]
def artikelenNaOntheffing (artikelen ontheven : List String) (opVerzoek serGehoord ingetrokken binnenBeperkingen : Bool) : List String :=
  if opVerzoek && serGehoord && !ingetrokken && binnenBeperkingen then artikelen.filter (!ontheven.contains ·) else artikelen

/-- Art. 2:63c, 2:63d en 2:63e: het regime geldt op deze dag voor de coöperatie: verplicht, zonder vrijstelling. -/
@[artikel "2:63c" 1, artikel "2:63d" 1]
def art2_63c_verplicht (o : Structuuropgaaf) (b : Beheercooperatie) (op : Dag) : Bool := o.regimeGeldt op && !b.vrijgesteld

/-- **Een holding is alleen vrij als het personeel op het niveau eronder meepraat.** Een ontheffing kan één artikel wegnemen en de rest laten staan, geldt alleen binnen haar beperkingen en vervalt bij intrekking. -/
theorem art2_63d_holding : let o : Structuuropgaaf := { ingeschreven := Datum.nr ⟨2020, 7, 1⟩ }
    art2_63c_verplicht o ⟨true, true⟩ (Datum.nr ⟨2026, 1, 1⟩) = false ∧ art2_63c_verplicht o ⟨true, false⟩ (Datum.nr ⟨2026, 1, 1⟩) = true ∧
    art2_63c_verplicht o ⟨false, true⟩ (Datum.nr ⟨2026, 1, 1⟩) = true ∧ artikelenNaOntheffing ["2:63f", "2:63j"] ["2:63j"] true true false true = ["2:63f"] ∧
    artikelenNaOntheffing ["2:63f", "2:63j"] ["2:63j"] true true false false = ["2:63f", "2:63j"] ∧
    artikelenNaOntheffing ["2:63f", "2:63j"] ["2:63j"] true false false true = ["2:63f", "2:63j"] ∧ artikelenNaOntheffing ["2:63f", "2:63j"] ["2:63j"] true true true true = ["2:63f", "2:63j"] := by
  decide +kernel

/-! ## Welke ondernemingsraad (art. 2:63f lid 11) -/

/-- De ondernemingsraden in een concern. -/
@[artikel "2:63f" 11, artikel "2:107a" 4, artikel "2:158" 11]
structure Radenveld where
  /-- De nummers van de ondernemingsraden van de rechtspersoon en van de maatschappijen die meetellen. -/
  raden : List Nat
  centraleRaad : Option Nat := none
  deriving DecidableEq, Repr

/-- De raden die de bevoegdheid hebben: de centrale raad als die er is, en anders alle raden. -/
@[artikel "2:63f" 11, artikel "2:107a" 4, artikel "2:158" 11]
def Radenveld.bevoegd (r : Radenveld) : List Nat := r.centraleRaad.elim r.raden ([·])

/-- Art. 2:63f lid 11: deze raad mag het besluit nemen: hij is bevoegd en heeft er ten minste één keer over overlegd met de rechtspersoon. Meer raden zijn "gelijkelijk bevoegd". -/
@[artikel "2:63f" 11]
def art2_63f_lid11_magBesluiten (r : Radenveld) (raad : Nat) (overlegd : Bool) : Bool := r.bevoegd.contains raad && overlegd

/-- **Is er een centrale ondernemingsraad, dan verliezen de andere raden hun stem.** Zonder overleg kan geen raad bezwaar maken. -/
theorem art2_63f_lid11_centraal (rs : List Nat) (c n : Nat) (h : n ≠ c) : art2_63f_lid11_magBesluiten ⟨rs, some c⟩ n true = false ∧
    art2_63f_lid11_magBesluiten ⟨rs, some c⟩ c true = true ∧ art2_63f_lid11_magBesluiten ⟨[1, 2], none⟩ 2 true = true ∧ art2_63f_lid11_magBesluiten ⟨[1, 2], none⟩ 2 false = false := by
  simp [art2_63f_lid11_magBesluiten, Radenveld.bevoegd, h]

/-! ## De voordracht en het bezwaar (art. 2:63f) -/

/-- Art. 2:63f lid 1 en 3 en 2:158 lid 1 en 2: de raad is voltallig: ten minste drie leden. Zijn het er minder, dan moet de raad onverwijld aanvullen. -/
@[artikel "2:63f" 1, artikel "2:63f" 3, artikel "2:158" 1, artikel "2:158" 2]
def raadVoltallig (leden : Nat) : Bool := decide (3 ≤ leden)

/-- Art. 2:63f lid 3, 2:158 lid 2 en 2:268 lid 2: de raad doet wat hij moet: is hij niet voltallig, dan zorgt hij "onverwijld" voor "maatregelen tot aanvulling van zijn ledental". -/
@[artikel "2:63f" 3, artikel "2:158" 2, artikel "2:268" 2]
def raadVultAan (leden : Nat) (maatregelenOnverwijld : Bool) : Bool := raadVoltallig leden || maatregelenOnverwijld

/-- Art. 2:63f lid 2: voor deze commissaris is een voordracht van de raad nodig: hij is niet al benoemd "bij de akte van oprichting of voordat dit artikel op de rechtspersoon van toepassing is geworden". -/
@[artikel "2:63f" 2]
def art2_63f_lid2_voordrachtNodig (bijAkteVanOprichting : Bool) (benoemd regimeSinds : Dag) : Bool := !bijAkteVanOprichting && decide (regimeSinds ≤ benoemd)

/-- Wie bij een coöperatie iemand mag aanbevelen (art. 2:63f lid 4). -/
@[artikel "2:63f" 4]
inductive Aanbeveler where
  | algemeneVergadering | ondernemingsraad | bestuur
  | individueelLid
  deriving DecidableEq, Repr

/-- Art. 2:63f lid 4: hij kan een kandidaat aanbevelen. -/
@[artikel "2:63f" 4]
def Aanbeveler.magAanbevelen (a : Aanbeveler) : Bool := a != .individueelLid

/-- Art. 2:63f lid 4, tweede zin: de raad deed tegenover hem wat hij moest: wie mag aanbevelen, hoort "tijdig …, wanneer en ten gevolge waarvan" er een plaats moet worden vervuld. -/
@[artikel "2:63f" 4]
def Aanbeveler.behoorlijkIngelicht (a : Aanbeveler) (tijdig wanneerVermeld oorzaakVermeld : Bool) : Bool := !a.magAanbevelen || (tijdig && wanneerVermeld && oorzaakVermeld)

/-- **Vertelt de raad wel dat er een plaats vrijkomt maar niet waardoor, dan schiet hij tekort tegenover de ondernemingsraad**; een los lid hoeft niets te horen. Wie er al zat toen het regime ging gelden, hoeft niet te worden voorgedragen, en een raad van
twee moet meteen op zoek naar een derde. -/
theorem art2_63f_lid2_tot_4 : let sinds := Datum.nr ⟨2026, 7, 1⟩
    Aanbeveler.ondernemingsraad.behoorlijkIngelicht true true false = false ∧ Aanbeveler.bestuur.behoorlijkIngelicht true true true = true ∧ Aanbeveler.algemeneVergadering.behoorlijkIngelicht false true true = false ∧
    Aanbeveler.bestuur.behoorlijkIngelicht true false true = false ∧ Aanbeveler.individueelLid.behoorlijkIngelicht false false false = true ∧
    art2_63f_lid2_voordrachtNodig false (sinds - 1) sinds = false ∧ art2_63f_lid2_voordrachtNodig false sinds sinds = true ∧ art2_63f_lid2_voordrachtNodig true sinds sinds = false ∧
    raadVultAan 2 false = false ∧ raadVultAan 2 true = true ∧ raadVultAan 3 false = true := by decide +kernel

/-- Waarom de ondernemingsraad of de algemene vergadering bezwaar maakt (art. 2:63f lid 6). -/
@[artikel "2:63f" 6]
inductive Bezwaargrond where
  /-- a: de vrijgekomen plaats of de naam van de kandidaat is niet behoorlijk meegedeeld. -/
  | mededelingGebrekkig
  /-- b: de verwachting dat de kandidaat ongeschikt zal zijn. -/
  | ongeschikt
  /-- c: de verwachting dat de raad niet naar behoren zal zijn samengesteld. -/
  | samenstelling
  | anders
  deriving DecidableEq, Repr

/-- Een bezwaar van een ondernemingsraad (art. 2:63f lid 6, 7 en 11). -/
@[artikel "2:63f" 6, artikel "2:63f" 7, artikel "2:63f" 11]
structure BezwaarOndernemingsraad where
  dag : Dag
  grond : Bezwaargrond
  /-- Lid 7: "onder opgave van redenen medegedeeld". -/
  redenenMeegedeeld : Bool := true
  /-- Het nummer van de raad die bezwaar maakt. -/
  raad : Nat := 1
  /-- Lid 11: hij heeft er eerst over overlegd met de rechtspersoon. -/
  overlegd : Bool := true
  deriving DecidableEq, Repr

/-- Een bezwaar van de algemene vergadering (art. 2:63f lid 6 en 7). -/
@[artikel "2:63f" 6, artikel "2:63f" 7]
structure BezwaarVergadering where
  /-- De dag van de vergadering waarin zij bezwaar maakte. -/
  dag : Dag
  grond : Bezwaargrond
  redenenMeegedeeld : Bool := true
  deriving DecidableEq, Repr

/-- Een voordracht van de raad van commissarissen, of bij art. 2:63g een benoeming zonder raad, en wat ermee gebeurt. -/
@[artikel "2:63f" 5, artikel "2:63f" 6, artikel "2:63f" 7, artikel "2:63f" 8, artikel "2:63g" 2]
structure VoordrachtCooperatie where
  /-- Lid 5: de dag van de kennisgeving aan algemene vergadering en ondernemingsraad, met de gegevens van art. 2:47a lid 2. -/
  kennisgeving : Dag
  /-- De ondernemingsraden die er zijn. -/
  raden : Radenveld := ⟨[1], none⟩
  bezwaarOR : Option BezwaarOndernemingsraad := none
  /-- De dag waarop de ondernemingskamer dat bezwaar ongegrond verklaarde, en op wiens verzoek; `none`: dat deed zij niet. -/
  ongegrondOpVerzoekVan : Option (Dag × OndernemingskamerVerzoeker) := none
  /-- De dagen van de algemene vergaderingen sinds de kennisgeving. -/
  vergaderingen : List Dag := []
  bezwaarAV : Option BezwaarVergadering := none
  /-- De dag waarop de algemene vergadering hem benoemde. -/
  benoemdOp : Option Dag := none
  /-- De dag van de vergadering die voor zijn benoeming bijeen is geroepen. -/
  daartoeBijeen : Option Dag := none
  /-- Het verzoek aan de ondernemingskamer om hem te benoemen: de dag en van wie. -/
  verzoekBenoeming : Option (Dag × OndernemingskamerVerzoeker) := none
  /-- De ondernemingskamer acht het bezwaar van de algemene vergadering gegrond. -/
  bezwaarAVGegrond : Bool := false
  /-- De dag waarop de ondernemingskamer hem benoemde; `none`: nog niet. -/
  kamerBenoemdOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Wie de commissaris benoemt. -/
@[artikel "2:63f" 2, artikel "2:63f" 8]
inductive BenoemerCommissaris where
  | algemeneVergadering | ondernemingskamer | raadVanCommissarissen
  deriving DecidableEq, Repr

/-- Art. 2:63f lid 6, 7 en 11: er is een bezwaar van de ondernemingsraad dat telt: "binnen twee maanden na de kennisgeving", op een van de drie gronden, met redenen, van een bevoegde raad en na overleg. -/
@[artikel "2:63f" 6, artikel "2:63f" 7, artikel "2:63f" 11]
def VoordrachtCooperatie.bezwaarRaadTelt (v : VoordrachtCooperatie) : Bool :=
  v.bezwaarOR.any fun b => binnenTermijn v.kennisgeving (.maanden 2) (some b.dag) && b.grond != .anders && b.redenenMeegedeeld && art2_63f_lid11_magBesluiten v.raden b.raad b.overlegd

/-- Art. 2:63f lid 6 en 8 en 2:63g lid 2: dat bezwaar houdt de benoeming tegen, tenzij de ondernemingskamer het ongegrond verklaarde op verzoek van de vertegenwoordiger die `namens` aanwees: de raad van commissarissen, of bij art. 2:63g de algemene
vergadering. -/
@[artikel "2:63f" 6, artikel "2:63f" 8, artikel "2:63g" 2]
def VoordrachtCooperatie.raadHoudtTegen (v : VoordrachtCooperatie) (namens : OndernemingskamerVerzoeker) : Bool := v.bezwaarRaadTelt && !v.ongegrondOpVerzoekVan.any (·.2 == namens)

/-- Art. 2:63f lid 6 en 2:63g lid 2: op deze dag staat vast dat de ondernemingsraad de benoeming niet tegenhoudt: zijn bezwaar is dan al ongegrond verklaard, of de twee maanden zijn voorbij zonder bezwaar dat telt. -/
@[artikel "2:63f" 6, artikel "2:63g" 2]
def VoordrachtCooperatie.vrijVanRaad (v : VoordrachtCooperatie) (namens : OndernemingskamerVerzoeker) (op : Dag) : Bool :=
  if v.bezwaarRaadTelt then v.ongegrondOpVerzoekVan.any (fun (d, wie) => wie == namens && decide (d ≤ op)) else (AlgemeneTermijnenwet.einddag v.kennisgeving (.maanden 2)).any (· < op)

/-- Art. 2:63f lid 6 en 7: het bezwaar van de algemene vergadering telt: gemaakt in een vergadering, "uiterlijk in de eerste vergadering na die twee maanden", op een van de drie gronden en met redenen. -/
@[artikel "2:63f" 6, artikel "2:63f" 7]
def VoordrachtCooperatie.bezwaarVergaderingTelt (v : VoordrachtCooperatie) : Bool :=
  v.bezwaarAV.any fun b => b.grond != .anders && b.redenenMeegedeeld && decide (v.kennisgeving ≤ b.dag) && v.vergaderingen.contains b.dag &&
    (v.vergaderingen.filter fun d => (AlgemeneTermijnenwet.einddag v.kennisgeving (.maanden 2)).any (· < d)).all (b.dag ≤ ·)

/-- Art. 2:63f lid 8, tweede zin: de raad van commissarissen kan de ondernemingskamer vragen hem te benoemen: na het bezwaar van de vergadering, of nadat zij hem "niet in haar daartoe bijeengeroepen vergadering heeft benoemd". Elk van beide is genoeg:
een later bezwaar maakt een verzoek dat al kon niet ontoelaatbaar. -/
@[artikel "2:63f" 8]
def VoordrachtCooperatie.verzoekKan (v : VoordrachtCooperatie) : Bool :=
  v.verzoekBenoeming.any fun (d, wie) => wie == .raadVanCommissarissen &&
    ((v.bezwaarVergaderingTelt && v.bezwaarAV.any (·.dag ≤ d)) || (v.benoemdOp.isNone && v.daartoeBijeen.any (· ≤ d)))

/-- Art. 2:63f lid 2, 6 en 8: wie de kandidaat benoemt, of `none`. De vergadering benoemt hem, tenzij de ondernemingsraad hem tegenhoudt of zij zelf bezwaar maakt; vanaf wanneer dat werkt, zegt `benoemingWerkt`. Maakt zij bezwaar of benoemt zij hem
niet, dan doet de ondernemingskamer het op verzoek, tenzij zij het bezwaar van de vergadering gegrond acht. Zij kan dat pas doen als de ondernemingsraad hem niet meer kan tegenhouden: diens bezwaar moet zij immers eerst ongegrond verklaren. -/
@[artikel "2:63f" 2, artikel "2:63f" 6, artikel "2:63f" 8]
def VoordrachtCooperatie.benoemdDoor (v : VoordrachtCooperatie) : Option BenoemerCommissaris :=
  if v.raadHoudtTegen .raadVanCommissarissen then none
  else if v.benoemdOp.isSome && !v.bezwaarVergaderingTelt then some .algemeneVergadering
  else if v.verzoekKan && !(v.bezwaarVergaderingTelt && v.bezwaarAVGegrond) && v.kamerBenoemdOp.all (v.vrijVanRaad .raadVanCommissarissen) then some .ondernemingskamer
  else none

/-- Art. 2:63f lid 6 en 8: hij is op deze dag commissaris. Benoemt de vergadering hem al binnen de twee maanden, dan werkt dat zodra die zonder bezwaar van de ondernemingsraad voorbij zijn, of vanaf de dag waarop zijn bezwaar ongegrond is verklaard. De wet zegt
niet wat een vroege benoeming waard is; dit is dezelfde vorm als bij art. 2:63g lid 2. -/
@[artikel "2:63f" 6, artikel "2:63f" 8]
def VoordrachtCooperatie.benoemingWerkt (v : VoordrachtCooperatie) (op : Dag) : Bool :=
  match v.benoemdDoor with
  | some .algemeneVergadering => v.benoemdOp.any (· ≤ op) && v.vrijVanRaad .raadVanCommissarissen op
  | some .ondernemingskamer => v.kamerBenoemdOp.any (· ≤ op)
  | _ => false

/-- Art. 2:63f lid 5: de voordracht noemt de gegevens van art. 2:47a lid 2. -/
@[artikel "2:63f" 5]
def art2_63f_lid5_volledig (naam gegevensEnBetrekkingen gemotiveerd herbenoeming functionerenMeegewogen : Bool) : Bool :=
  naam && art2_47a_voordracht gegevensEnBetrekkingen gemotiveerd herbenoeming functionerenMeegewogen

/-- Art. 2:63f lid 9 en 10: de procedure bij de ondernemingskamer. Uitkomst: (verweer toegelaten, rechtsmiddel, veroordeling
in de proceskosten mogelijk). -/
@[artikel "2:63f" 9, artikel "2:63f" 10]
def art2_63f_procedure (vertegenwoordigerLedenvergadering vertegenwoordigerOR orMaakteBezwaar : Bool) : Bool × Bool × Bool :=
  (vertegenwoordigerLedenvergadering || (vertegenwoordigerOR && orMaakteBezwaar), false, false)

/-- **Beide kanten kunnen de voordracht tegenhouden, en in beide gevallen beslist de ondernemingskamer.** Bezwaar van de ondernemingsraad na twee maanden, of op een grond die de wet niet
noemt, telt niet. Alleen de raad van commissarissen kan het ongegrond laten verklaren. Benoemt de vergadering hem niet, dan benoemt de kamer op verzoek. -/
theorem art2_63f_uitkomsten : let d := Datum.nr ⟨2026, 9, 1⟩; let laatste := Datum.nr ⟨2026, 11, 2⟩; let av := Datum.nr ⟨2026, 11, 20⟩
    let v : VoordrachtCooperatie := { kennisgeving := d, vergaderingen := [av], daartoeBijeen := some av, benoemdOp := some av }
    let bezwaar (dag : Dag) (g : Bezwaargrond) : VoordrachtCooperatie := { v with bezwaarOR := some { dag, grond := g } }
    let verzoek := some (av + 5, OndernemingskamerVerzoeker.raadVanCommissarissen)
    let tegen : VoordrachtCooperatie := { v with benoemdOp := none, bezwaarAV := some { dag := av, grond := .samenstelling }, verzoekBenoeming := verzoek }
    v.benoemdDoor = some .algemeneVergadering ∧ (bezwaar laatste .ongeschikt).benoemdDoor = none ∧ (bezwaar (laatste + 1) .ongeschikt).benoemdDoor = some .algemeneVergadering ∧
    (bezwaar laatste .anders).benoemdDoor = some .algemeneVergadering ∧
    ({ bezwaar laatste .samenstelling with ongegrondOpVerzoekVan := some (laatste + 30, .raadVanCommissarissen) } : VoordrachtCooperatie).benoemdDoor = some .algemeneVergadering ∧
    ({ bezwaar laatste .samenstelling with ongegrondOpVerzoekVan := some (laatste + 30, .algemeneVergadering) } : VoordrachtCooperatie).benoemdDoor = none ∧
    ({ v with benoemdOp := none } : VoordrachtCooperatie).benoemdDoor = none ∧ ({ v with benoemdOp := none, verzoekBenoeming := verzoek } : VoordrachtCooperatie).benoemdDoor = some .ondernemingskamer ∧
    tegen.benoemdDoor = some .ondernemingskamer ∧ ({ tegen with bezwaarAVGegrond := true } : VoordrachtCooperatie).benoemdDoor = none := by decide +kernel

/-- **De raad van commissarissen kan de vergadering niet overslaan.** Vóór de vergadering die voor de benoeming bijeenkomt, benoemt de ondernemingskamer niemand, en op verzoek van een ander ook niet. De vergadering kan nog bezwaar maken in haar eerste
bijeenkomst na de twee maanden, niet in een latere; een vergadering op de laatste dag van die termijn is er nog geen na. De raad kan pas naar de ondernemingskamer als de vergadering
bezwaar heeft gemaakt. -/
theorem art2_63f_dagen : let d := Datum.nr ⟨2026, 9, 1⟩; let av1 := Datum.nr ⟨2026, 11, 20⟩; let av2 := Datum.nr ⟨2027, 1, 20⟩
    let v : VoordrachtCooperatie := { kennisgeving := d, vergaderingen := [d + 20, av1, av2], daartoeBijeen := some av1 }
    let verzoek (dag : Dag) (wie : OndernemingskamerVerzoeker) : VoordrachtCooperatie := { v with verzoekBenoeming := some (dag, wie) }
    let bezwaar (dag : Dag) : VoordrachtCooperatie := { v with bezwaarAV := some { dag, grond := .ongeschikt } }
    (verzoek (d + 7) .raadVanCommissarissen).benoemdDoor = none ∧ (verzoek av1 .raadVanCommissarissen).benoemdDoor = some .ondernemingskamer ∧ (verzoek av1 .ondernemingsraad).benoemdDoor = none ∧
    ({ verzoek av1 .raadVanCommissarissen with daartoeBijeen := none } : VoordrachtCooperatie).benoemdDoor = none ∧
    (bezwaar (d + 20)).bezwaarVergaderingTelt = true ∧ (bezwaar av1).bezwaarVergaderingTelt = true ∧ (bezwaar av2).bezwaarVergaderingTelt = false ∧ (bezwaar (d + 21)).bezwaarVergaderingTelt = false ∧
    ({ bezwaar d with vergaderingen := [d] } : VoordrachtCooperatie).bezwaarVergaderingTelt = true ∧
    ({ bezwaar av1 with vergaderingen := [Datum.nr ⟨2026, 11, 2⟩, av1] } : VoordrachtCooperatie).bezwaarVergaderingTelt = true ∧
    ({ bezwaar av2 with benoemdOp := some av2 } : VoordrachtCooperatie).benoemdDoor = some .algemeneVergadering ∧ ({ bezwaar av1 with benoemdOp := some av2 } : VoordrachtCooperatie).benoemdDoor = none ∧
    ({ bezwaar av1 with verzoekBenoeming := some (av1 - 1, .raadVanCommissarissen) } : VoordrachtCooperatie).benoemdDoor = none ∧
    ({ bezwaar av1 with daartoeBijeen := none, verzoekBenoeming := some (av1, .raadVanCommissarissen) } : VoordrachtCooperatie).benoemdDoor = some .ondernemingskamer := by decide +kernel

/-- **Een vroege benoeming is niet verloren, maar moet wachten.** Benoemt de vergadering op 21 september, dan is hij commissaris vanaf 3 november, als de ondernemingsraad zwijgt. Maakt die bezwaar, dan begint hij op de dag waarop de ondernemingskamer dat
ongegrond verklaart, niet eerder. Ook de kamer kan hem niet benoemen zolang de ondernemingsraad nog bezwaar kan maken. -/
theorem art2_63f_vroegeBenoeming : let d := Datum.nr ⟨2026, 9, 1⟩; let vrij := Datum.nr ⟨2026, 11, 3⟩; let uitspraak := Datum.nr ⟨2027, 2, 1⟩
    let v : VoordrachtCooperatie := { kennisgeving := d, vergaderingen := [d + 20], daartoeBijeen := some (d + 20), benoemdOp := some (d + 20) }
    let b : VoordrachtCooperatie := { v with bezwaarOR := some { dag := d + 30, grond := .ongeschikt } }
    let o : VoordrachtCooperatie := { b with ongegrondOpVerzoekVan := some (uitspraak, .raadVanCommissarissen) }
    let kamer (dag : Dag) : VoordrachtCooperatie := { v with benoemdOp := none, verzoekBenoeming := some (d + 21, .raadVanCommissarissen), kamerBenoemdOp := some dag }
    v.benoemingWerkt (vrij - 1) = false ∧ v.benoemingWerkt vrij = true ∧ b.benoemingWerkt (uitspraak + 60) = false ∧
    o.benoemingWerkt (uitspraak - 1) = false ∧ o.benoemingWerkt uitspraak = true ∧
    ({ v with benoemdOp := some (vrij + 9) } : VoordrachtCooperatie).benoemingWerkt (vrij + 8) = false ∧ ({ v with benoemdOp := some (vrij + 9) } : VoordrachtCooperatie).benoemingWerkt (vrij + 9) = true ∧
    (kamer (vrij - 1)).benoemdDoor = none ∧ (kamer vrij).benoemdDoor = some .ondernemingskamer ∧ (kamer (vrij + 5)).benoemingWerkt (vrij + 4) = false ∧ (kamer (vrij + 5)).benoemingWerkt (vrij + 5) = true ∧
    ({ kamer vrij with kamerBenoemdOp := none } : VoordrachtCooperatie).benoemingWerkt (vrij + 60) = false := by decide +kernel

/-- **Een bezwaar dat na het verzoek komt, haalt dat verzoek niet onderuit.** De vergadering van 21 september benoemt niet, de raad vraagt het op 22 september aan de ondernemingskamer en die benoemt op 5 november. Maakt de vergadering op 20 november alsnog
bezwaar, dan telt dat alleen als de kamer het gegrond acht. -/
theorem art2_63f_laterBezwaar : let av := Datum.nr ⟨2026, 9, 21⟩; let later := Datum.nr ⟨2026, 11, 20⟩
    let verzoek : VoordrachtCooperatie := { kennisgeving := Datum.nr ⟨2026, 9, 1⟩, vergaderingen := [av, later], daartoeBijeen := some av, verzoekBenoeming := some (av + 1, .raadVanCommissarissen) }
    let v : VoordrachtCooperatie := { verzoek with kamerBenoemdOp := some (Datum.nr ⟨2026, 11, 5⟩), bezwaarAV := some { dag := later, grond := .ongeschikt } }
    v.bezwaarVergaderingTelt = true ∧ v.benoemdDoor = some .ondernemingskamer ∧ ({ v with bezwaarAVGegrond := true } : VoordrachtCooperatie).benoemdDoor = none ∧
    ({ v with daartoeBijeen := none } : VoordrachtCooperatie).benoemdDoor = none := by decide +kernel

/-- **Een bezwaar zonder redenen, zonder overleg of van de verkeerde raad telt niet.** -/
theorem art2_63f_bezwaarVorm : let b : BezwaarOndernemingsraad := { dag := Datum.nr ⟨2026, 9, 10⟩, grond := .ongeschikt }
    let telt (b : BezwaarOndernemingsraad) (raden : Radenveld) := VoordrachtCooperatie.bezwaarRaadTelt { kennisgeving := Datum.nr ⟨2026, 9, 1⟩, raden, bezwaarOR := some b }
    telt b ⟨[1], none⟩ = true ∧ telt { b with redenenMeegedeeld := false } ⟨[1], none⟩ = false ∧ telt { b with overlegd := false } ⟨[1], none⟩ = false ∧ telt b ⟨[1, 2], some 3⟩ = false ∧ telt { b with raad := 3 } ⟨[1, 2], some 3⟩ = true ∧
    ({ kennisgeving := b.dag, vergaderingen := [b.dag], bezwaarAV := some { dag := b.dag, grond := .ongeschikt, redenenMeegedeeld := false } } : VoordrachtCooperatie).bezwaarVergaderingTelt = false ∧
    ({ kennisgeving := b.dag, vergaderingen := [b.dag], bezwaarAV := some { dag := b.dag, grond := .anders } } : VoordrachtCooperatie).bezwaarVergaderingTelt = false := by decide +kernel

/-- **Twee commissarissen is te weinig, en een los lid kan niemand aanbevelen.** Een voordracht zonder motivering voldoet niet, en tegen de ondernemingskamer staat niets meer open. -/
theorem art2_63f_vorm : raadVoltallig 2 = false ∧ raadVoltallig 3 = true ∧ Aanbeveler.individueelLid.magAanbevelen = false ∧
    [Aanbeveler.algemeneVergadering, .ondernemingsraad, .bestuur].all (·.magAanbevelen) = true ∧ art2_63f_lid5_volledig true true false false false = false ∧
    art2_63f_lid5_volledig true true true false false = true ∧ art2_63f_lid5_volledig false true true false false = false ∧ art2_63f_lid5_volledig true true true true false = false ∧
    art2_63f_procedure false true false = (false, false, false) ∧ art2_63f_procedure false true true = (true, false, false) ∧ art2_63f_procedure true false false = (true, false, false) := by decide

/-! ## Als er geen commissarissen zijn (art. 2:63g) -/

/-- Art. 2:63g lid 1: de voorbereiding is in orde als alle commissarissen ontbreken: wie de vergadering bijeenroept, vertelt ondernemingsraad en bestuur op tijd dat de benoeming op de
agenda staat, zodat zij iemand kunnen aanbevelen. -/
@[artikel "2:63g" 1]
def art2_63g_lid1_voorbereid (commissarissen : Nat) (raadTijdigIngelicht bestuurTijdigIngelicht : Bool) : Bool := decide (commissarissen = 0) && raadTijdigIngelicht && bestuurTijdigIngelicht

/-- Art. 2:63g lid 2: de benoeming door de vergadering werkt op deze dag. De ondernemingsraad heeft twee maanden voor bezwaar nadat hij "in kennis" is "gesteld van de naam van de benoemde persoon". Een kennisgeving van vóór de benoeming telt dus niet: toen was
er nog niemand benoemd. De ondernemingskamer kan het bezwaar ongegrond verklaren, op verzoek van een vertegenwoordiger die de algemene vergadering aanwees; dan "wordt de benoeming van kracht", dus vanaf die dag. Gelezen als een benoeming die pas werkt als de
twee maanden ongebruikt voorbij zijn. -/
@[artikel "2:63g" 2]
def art2_63g_lid2_werkt (v : VoordrachtCooperatie) (op : Dag) : Bool := v.benoemdOp.any (· ≤ v.kennisgeving) && v.vrijVanRaad .algemeneVergadering op

/-- **Wie door de vergadering zonder raad wordt gekozen, zit pas vast na twee maanden stilte van de ondernemingsraad.** Wie nooit is gekozen, wordt door die stilte geen commissaris, en wie de naam al vóór de verkiezing doorgeeft, moet het daarna nog eens doen. -/
theorem art2_63g_stilte : let d := Datum.nr ⟨2026, 9, 1⟩; let v : VoordrachtCooperatie := { kennisgeving := d, benoemdOp := some d }; let uitspraak := Datum.nr ⟨2027, 1, 15⟩
    let b : VoordrachtCooperatie := { v with bezwaarOR := some { dag := d + 5, grond := .ongeschikt } }
    art2_63g_lid2_werkt v (Datum.nr ⟨2026, 11, 2⟩) = false ∧ art2_63g_lid2_werkt v (Datum.nr ⟨2026, 11, 3⟩) = true ∧ art2_63g_lid2_werkt { v with benoemdOp := none } (Datum.nr ⟨2026, 11, 3⟩) = false ∧
    art2_63g_lid2_werkt { v with benoemdOp := some (d - 10) } (Datum.nr ⟨2026, 11, 2⟩) = false ∧ art2_63g_lid2_werkt { v with benoemdOp := some (d - 10) } (Datum.nr ⟨2026, 11, 3⟩) = true ∧
    art2_63g_lid2_werkt { v with benoemdOp := some (d + 1) } (Datum.nr ⟨2027, 11, 3⟩) = false ∧ art2_63g_lid2_werkt b (Datum.nr ⟨2027, 1, 1⟩) = false ∧
    art2_63g_lid2_werkt { b with ongegrondOpVerzoekVan := some (uitspraak, .algemeneVergadering) } (uitspraak - 1) = false ∧
    art2_63g_lid2_werkt { b with ongegrondOpVerzoekVan := some (uitspraak, .algemeneVergadering) } uitspraak = true ∧
    art2_63g_lid2_werkt { b with ongegrondOpVerzoekVan := some (uitspraak, .raadVanCommissarissen) } (uitspraak + 60) = false ∧
    art2_63g_lid1_voorbereid 0 true false = false ∧ art2_63g_lid1_voorbereid 0 false true = false ∧ art2_63g_lid1_voorbereid 0 true true = true ∧ art2_63g_lid1_voorbereid 1 true true = false := by decide +kernel

/-! ## Kring van leden, goedkeuring en het ene bestuur (art. 2:63h, 2:63j en 2:63k) -/

/-- Art. 2:63h lid 2: zoveel commissarissen mogen de statuten reserveren voor een kring: hooguit twee derde, en het moet een kring zijn "waartoe ten minste de leden van de rechtspersoon behoren". -/
@[artikel "2:63h" 2]
def art2_63h_lid2_kringToegestaan (alleLedenInKring : Bool) (uitKring totaal : Nat) : Bool := uitKring == 0 || (alleLedenInKring && decide (3 * uitKring ≤ 2 * totaal))

/-- Art. 2:63j lid 3: neemt de rechtspersoon zo'n besluit, dan is daarvoor "enig besluit vereist van het bestuur": samenwerking, deelneming, investering, massaontslag en arbeidsomstandigheden "als bedoeld in de onderdelen
d, e, f, j en k", dus alleen als het besluit zo groot of ingrijpend is dat ook lid 1 geldt. -/
@[artikel "2:63j" 3]
def Structuurbesluit.bestuursbesluitVereist (b : Structuurbesluit) (vermogen : Nat) : Bool :=
  (match b with
    | .samenwerking _ | .deelneming _ | .deelnemingWijzigen _ _ | .investering _ | .massaontslag _ _ | .arbeidsomstandigheden _ _ => true
    | _ => false) && b.goedkeuringNodig false vermogen

/-- **Bij een coöperatie moet het bestuur over een massaontslag zelf een besluit nemen**, zodat er iets goed te keuren valt; een directeur kan het niet stilletjes doen. Een kleine aankoop of één ontslag kan hij wel zelf afhandelen. Van drie zetels
mogen er twee voor leden zijn, van vier ook maar twee, en geen enkele voor een kring waar niet alle leden in zitten. -/
theorem art2_63j_bestuursbesluit (k : Nat) : (Structuurbesluit.massaontslag true true).bestuursbesluitVereist k = true ∧ (Structuurbesluit.massaontslag false true).bestuursbesluitVereist k = false ∧
    (Structuurbesluit.investering k).bestuursbesluitVereist (4 * k) = true ∧ (Structuurbesluit.investering k).bestuursbesluitVereist (4 * k + 1) = false ∧ (Structuurbesluit.deelneming k).bestuursbesluitVereist (4 * k) = true ∧
    (Structuurbesluit.deelnemingWijzigen k true).bestuursbesluitVereist (4 * k) = true ∧ (Structuurbesluit.samenwerking true).bestuursbesluitVereist k = true ∧ (Structuurbesluit.arbeidsomstandigheden true true).bestuursbesluitVereist k = true ∧
    Structuurbesluit.statutenwijziging.bestuursbesluitVereist k = false ∧ Structuurbesluit.schuldbrieven.bestuursbesluitVereist k = false ∧
    art2_63h_lid2_kringToegestaan true 2 3 = true ∧ art2_63h_lid2_kringToegestaan true 3 4 = false ∧ art2_63h_lid2_kringToegestaan true 2 4 = true ∧ art2_63h_lid2_kringToegestaan false 1 3 = false ∧ art2_63h_lid2_kringToegestaan false 0 3 = true := by
  simp [Structuurbesluit.bestuursbesluitVereist, Structuurbesluit.goedkeuringNodig, art2_63h_lid2_kringToegestaan]

/-- Art. 2:63k lid 2 en 3 (nog niet in werking) en 2:164a lid 3 en 4: bij één bestuur vraagt zo'n besluit de instemming van de meerderheid van de niet uitvoerende bestuurders, en kan geen
bestuurder het alleen nemen. -/
@[artikel "2:63k" 2, artikel "2:63k" 3, artikel "2:164a" 3, artikel "2:164a" 4]
def goedkeuringNietUitvoerenden (goedkeuringNodig alleenDoorEenBestuurder : Bool) (voor nietUitvoerend : Nat) : Bool :=
  !goedkeuringNodig || (!alleenDoorEenBestuurder && decide (nietUitvoerend < 2 * voor))

/-- Art. 2:63k lid 1: de grote coöperatie kan op deze dag in plaats van een raad van commissarissen niet uitvoerende bestuurders hebben. -/
@[artikel "2:63k" 1]
def art2_63k_lid1_zonderRaad (op : Datum) (takenVerdeeld : Bool) : Bool := art2_44a_inwerking.any (·.nr ≤ op.nr) && takenVerdeeld

/-- Art. 2:63k lid 1, tweede zin (nog niet in werking): deze bepaling over de raad van commissarissen of een commissaris geldt dan ook voor de niet uitvoerende bestuurders: "artikel 63f leden 2 tot en met 11 en artikelen 63g tot met 63i". -/
@[artikel "2:63k" 1]
def art2_63k_lid1_vanToepassing (artikelnummer : String) (lid : Nat) : Bool := (artikelnummer == "63f" && decide (2 ≤ lid ∧ lid ≤ 11)) || ["63g", "63h", "63i"].contains artikelnummer

/-- **Ook niet uitvoerende bestuurders moeten straks met ten minste drie zijn (art. 2:63f lid 3) en om de vier jaar aftreden (art. 2:63i lid 1).** De plicht om een raad van commissarissen te hebben (art. 2:63f lid 1) gaat niet op hen over, en voor de besluiten van
art. 2:63j heeft art. 2:63k lid 2 een eigen regel. -/
theorem art2_63k_lid1_watGeldt : [1, 2, 3, 11, 12].map (art2_63k_lid1_vanToepassing "63f") = [false, true, true, true, false] ∧ ["63e", "63g", "63h", "63i", "63j"].map (art2_63k_lid1_vanToepassing · 1) = [false, true, true, true, false] := by decide

/-- **De grote coöperatie heeft nu nog altijd een aparte raad nodig**; een grote nv kan al kiezen (art. 2:164a). -/
theorem art2_63k_nogNiet (v : Bool) : art2_63k_lid1_zonderRaad peildatum v = false := rfl

/-- **Twee van de vier niet uitvoerende bestuurders is geen meerderheid**, en een gemachtigde directeur kan een groot besluit niet op eigen houtje nemen. -/
theorem goedkeuringNietUitvoerenden_meerderheid (k : Nat) : goedkeuringNietUitvoerenden true false 2 4 = false ∧ goedkeuringNietUitvoerenden true false 3 4 = true ∧
    goedkeuringNietUitvoerenden true true 4 4 = false ∧ goedkeuringNietUitvoerenden (Structuurbesluit.anders.goedkeuringNodig false k) true 0 4 = true := by
  refine ⟨by decide, by decide, by decide, rfl⟩

/-- Art. 2:63g lid 3: ook als er geen commissarissen zijn, beslist alleen een ondernemingsraad die bevoegd is en overlegde (art. 2:63f lid 11), en is de uitspraak van de ondernemingskamer het laatste woord, zonder kostenveroordeling (lid 10). Uitkomst: (bezwaar
mogelijk, rechtsmiddel mogelijk, veroordeling in de proceskosten mogelijk). -/
@[artikel "2:63g" 3]
def art2_63g_lid3 (r : Radenveld) (raad : Nat) (overlegd : Bool) : Bool × Bool × Bool := (art2_63f_lid11_magBesluiten r raad overlegd, (art2_63f_procedure false true true).2)

/-- **Een lege raad geeft de ondernemingsraad niet meer rechten**: zonder overleg is er ook dan geen bezwaar. -/
theorem art2_63g_lid3_overleg : art2_63g_lid3 ⟨[1, 2], none⟩ 1 false = (false, false, false) ∧ art2_63g_lid3 ⟨[1, 2], none⟩ 1 true = (true, false, false) ∧ art2_63g_lid3 ⟨[1, 2], some 3⟩ 1 true = (false, false, false) := by decide

/-- Art. 2:63i lid 2 en 2:161 lid 2, laatste zin: deze ondernemingsraad kan het ontslag van een commissaris vragen. Bij de coöperatie geldt art. 2:63f lid 11, met de eis dat hij eerst overlegt; bij een vennootschap art. 2:158 lid 11, dat die eis niet kent. -/
@[artikel "2:63i" 2, artikel "2:161" 2]
def raadMagOntslagVragen (vennootschap : Bool) (r : Radenveld) (raad : Nat) (overlegd : Bool) : Bool := if vennootschap then r.bevoegd.contains raad else art2_63f_lid11_magBesluiten r raad overlegd

/-- **Bij een coöperatie moet de ondernemingsraad eerst overleggen voordat hij om ontslag van een commissaris vraagt, bij een nv niet.** Is er een centrale raad, dan is het bij allebei aan hem. -/
theorem raadMagOntslagVragen_verschil (v o : Bool) : raadMagOntslagVragen false ⟨[1, 2], none⟩ 1 false = false ∧ raadMagOntslagVragen true ⟨[1, 2], none⟩ 1 false = true ∧ raadMagOntslagVragen false ⟨[1, 2], none⟩ 1 true = true ∧
    raadMagOntslagVragen v ⟨[1, 2], some 3⟩ 1 o = false ∧ raadMagOntslagVragen v ⟨[1, 2], some 3⟩ 3 true = true := by cases v <;> cases o <;> decide

end Wetgeving.BurgerlijkWetboek
