import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Bestuurstaken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Cooperatie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Structuurregime

/-!
# Burgerlijk Wetboek Boek 2, titel 3 afdeling 2: commissarissen bij de grote coöperatie (art. 2:63d–2:63k)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Art. 2:63a–2:63c, 2:63e, 2:63i en de lijst van 2:63j staan in `Boek2/Structuurregime.lean`, omdat titel 4 en 5 er hetzelfde over zeggen. Art. 2:63k is nog niet in werking.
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

/-- Art. 2:63d lid 2 en 2:156: de minister kan ontheffing geven van een of meer artikelen, op verzoek en na de Sociaal-Economische Raad te hebben gehoord. Uitkomst: de artikelen die nog
gelden. -/
@[artikel "2:63d" 2, artikel "2:156"]
def artikelenNaOntheffing (artikelen ontheven : List String) (opVerzoek serGehoord ingetrokken : Bool) : List String :=
  if opVerzoek && serGehoord && !ingetrokken then artikelen.filter (!ontheven.contains ·) else artikelen

/-- Art. 2:63c, 2:63d en 2:63e: het regime geldt op deze dag voor de coöperatie: verplicht, zonder vrijstelling. -/
@[artikel "2:63c" 1, artikel "2:63d" 1]
def art2_63c_verplicht (o : Structuuropgaaf) (b : Beheercooperatie) (op : Dag) : Bool := o.regimeGeldt op && !b.vrijgesteld

/-- **Een holding is alleen vrij als het personeel op het niveau eronder meepraat.** Een ontheffing kan één artikel wegnemen en de rest laten staan, en vervalt bij intrekking. -/
theorem art2_63d_holding : let o : Structuuropgaaf := { ingeschreven := Datum.nr ⟨2020, 7, 1⟩ }
    art2_63c_verplicht o ⟨true, true⟩ (Datum.nr ⟨2026, 1, 1⟩) = false ∧ art2_63c_verplicht o ⟨true, false⟩ (Datum.nr ⟨2026, 1, 1⟩) = true ∧
    art2_63c_verplicht o ⟨false, true⟩ (Datum.nr ⟨2026, 1, 1⟩) = true ∧ artikelenNaOntheffing ["2:63f", "2:63j"] ["2:63j"] true true false = ["2:63f"] ∧
    artikelenNaOntheffing ["2:63f", "2:63j"] ["2:63j"] true false false = ["2:63f", "2:63j"] ∧ artikelenNaOntheffing ["2:63f", "2:63j"] ["2:63j"] true true true = ["2:63f", "2:63j"] := by
  decide +kernel

/-! ## De voordracht en het bezwaar (art. 2:63f) -/

/-- Art. 2:63f lid 1 en 3 en 2:158 lid 1 en 2: de raad is voltallig: ten minste drie leden. Zijn het er minder, dan moet de raad onverwijld aanvullen. -/
@[artikel "2:63f" 1, artikel "2:63f" 3, artikel "2:158" 1, artikel "2:158" 2]
def raadVoltallig (leden : Nat) : Bool := decide (3 ≤ leden)

/-- Wie bij een coöperatie iemand mag aanbevelen (art. 2:63f lid 4). -/
@[artikel "2:63f" 4]
inductive Aanbeveler where
  | algemeneVergadering | ondernemingsraad | bestuur
  | individueelLid
  deriving DecidableEq, Repr

/-- Art. 2:63f lid 4: hij kan een kandidaat aanbevelen, en de raad moet hem tijdig vertellen dat er een plaats vrijkomt en waardoor. -/
@[artikel "2:63f" 4]
def Aanbeveler.magAanbevelen (a : Aanbeveler) : Bool := a != .individueelLid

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

/-- Een voordracht van de raad van commissarissen en wat ermee gebeurt. -/
@[artikel "2:63f" 5, artikel "2:63f" 6, artikel "2:63f" 7, artikel "2:63f" 8]
structure VoordrachtCooperatie where
  /-- Lid 5: de dag van de kennisgeving aan algemene vergadering en ondernemingsraad, met de gegevens van art. 2:47a lid 2. -/
  kennisgeving : Dag
  /-- Bezwaar van de ondernemingsraad, met redenen meegedeeld. -/
  bezwaarOR : Option (Dag × Bezwaargrond) := none
  /-- De ondernemingskamer verklaarde dat bezwaar ongegrond. -/
  bezwaarOROngegrond : Bool := false
  /-- Bezwaar van de algemene vergadering, uiterlijk in de eerste vergadering na de twee maanden. -/
  bezwaarAV : Option Bezwaargrond := none
  avBenoemt : Bool := false
  /-- De raad vraagt de ondernemingskamer de kandidaat te benoemen. -/
  verzoekBenoeming : Bool := false
  /-- De ondernemingskamer acht het bezwaar van de algemene vergadering gegrond. -/
  bezwaarAVGegrond : Bool := false
  deriving DecidableEq, Repr

/-- Wie de commissaris benoemt. -/
@[artikel "2:63f" 2, artikel "2:63f" 8]
inductive BenoemerCommissaris where
  | algemeneVergadering | ondernemingskamer | raadVanCommissarissen
  deriving DecidableEq, Repr

/-- Art. 2:63f lid 6 en 7: het bezwaar van de ondernemingsraad staat aan benoeming in de weg: binnen twee maanden, op een van de drie gronden en niet door de ondernemingskamer ongegrond
verklaard. -/
@[artikel "2:63f" 6, artikel "2:63f" 7, artikel "2:63f" 8]
def VoordrachtCooperatie.raadHoudtTegen (v : VoordrachtCooperatie) : Bool :=
  v.bezwaarOR.any (fun (d, g) => binnenTermijn v.kennisgeving (.maanden 2) (some d) && g != .anders) && !v.bezwaarOROngegrond

/-- Art. 2:63f lid 2, 6 en 8: wie de kandidaat benoemt, of `none`. Houdt de algemene vergadering de benoeming tegen, dan kan de ondernemingskamer hem toch benoemen, tenzij zij het bezwaar
van de vergadering gegrond acht. -/
@[artikel "2:63f" 2, artikel "2:63f" 6, artikel "2:63f" 8]
def VoordrachtCooperatie.benoemdDoor (v : VoordrachtCooperatie) : Option BenoemerCommissaris :=
  let avBezwaar := v.bezwaarAV.any (· != .anders)
  if v.raadHoudtTegen then none
  else if v.avBenoemt && !avBezwaar then some .algemeneVergadering
  else if v.verzoekBenoeming && !(avBezwaar && v.bezwaarAVGegrond) then some .ondernemingskamer else none

/-- Art. 2:63f lid 5: de voordracht noemt de gegevens van art. 2:47a lid 2. -/
@[artikel "2:63f" 5]
def art2_63f_lid5_volledig (naam gegevensEnBetrekkingen gemotiveerd herbenoeming functionerenMeegewogen : Bool) : Bool :=
  naam && art2_47a_toets false true false gegevensEnBetrekkingen gemotiveerd herbenoeming functionerenMeegewogen

/-- Art. 2:63f lid 9 en 10: de procedure bij de ondernemingskamer. Uitkomst: (verweer toegelaten, rechtsmiddel, veroordeling
in de proceskosten mogelijk). -/
@[artikel "2:63f" 9, artikel "2:63f" 10]
def art2_63f_procedure (vertegenwoordigerLedenvergadering vertegenwoordigerOR orMaakteBezwaar : Bool) : Bool × Bool × Bool :=
  (vertegenwoordigerLedenvergadering || (vertegenwoordigerOR && orMaakteBezwaar), false, false)

/-- **Beide kanten kunnen de voordracht tegenhouden, en in beide gevallen beslist de ondernemingskamer.** Bezwaar van de ondernemingsraad na twee maanden, of op een grond die de wet niet
noemt, telt niet. Zit de vergadering stil, dan benoemt de kamer op verzoek. -/
theorem art2_63f_uitkomsten : let d := Datum.nr ⟨2026, 9, 1⟩; let laatste := Datum.nr ⟨2026, 11, 2⟩
    let v : VoordrachtCooperatie := { kennisgeving := d, avBenoemt := true }
    v.benoemdDoor = some .algemeneVergadering ∧ ({ v with bezwaarOR := some (laatste, .ongeschikt) } : VoordrachtCooperatie).benoemdDoor = none ∧
    ({ v with bezwaarOR := some (laatste + 1, .ongeschikt) } : VoordrachtCooperatie).benoemdDoor = some .algemeneVergadering ∧
    ({ v with bezwaarOR := some (laatste, .anders) } : VoordrachtCooperatie).benoemdDoor = some .algemeneVergadering ∧
    ({ v with bezwaarOR := some (laatste, .samenstelling), bezwaarOROngegrond := true } : VoordrachtCooperatie).benoemdDoor = some .algemeneVergadering ∧
    ({ v with avBenoemt := false } : VoordrachtCooperatie).benoemdDoor = none ∧ ({ v with avBenoemt := false, verzoekBenoeming := true } : VoordrachtCooperatie).benoemdDoor = some .ondernemingskamer ∧
    ({ v with bezwaarAV := some .samenstelling, verzoekBenoeming := true } : VoordrachtCooperatie).benoemdDoor = some .ondernemingskamer ∧
    ({ v with bezwaarAV := some .samenstelling, verzoekBenoeming := true, bezwaarAVGegrond := true } : VoordrachtCooperatie).benoemdDoor = none := by decide +kernel

/-- **Twee commissarissen is te weinig, en een los lid kan niemand aanbevelen.** Een voordracht zonder motivering voldoet niet, en tegen de ondernemingskamer staat niets meer open. -/
theorem art2_63f_vorm : raadVoltallig 2 = false ∧ raadVoltallig 3 = true ∧ Aanbeveler.individueelLid.magAanbevelen = false ∧
    [Aanbeveler.algemeneVergadering, .ondernemingsraad, .bestuur].all (·.magAanbevelen) = true ∧ art2_63f_lid5_volledig true true false false false = false ∧
    art2_63f_lid5_volledig true true true false false = true ∧ art2_63f_lid5_volledig false true true false false = false ∧ art2_63f_lid5_volledig true true true true false = false ∧
    art2_63f_procedure false true false = (false, false, false) ∧ art2_63f_procedure false true true = (true, false, false) ∧ art2_63f_procedure true false false = (true, false, false) := by decide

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

/-! ## Als er geen commissarissen zijn (art. 2:63g) -/

/-- Art. 2:63g lid 1: de voorbereiding is in orde als alle commissarissen ontbreken: wie de vergadering bijeenroept, vertelt ondernemingsraad en bestuur op tijd dat de benoeming op de
agenda staat, zodat zij iemand kunnen aanbevelen. -/
@[artikel "2:63g" 1]
def art2_63g_lid1_voorbereid (commissarissen : Nat) (raadIngelicht bestuurIngelicht : Bool) : Bool := decide (commissarissen = 0) && raadIngelicht && bestuurIngelicht

/-- Art. 2:63g lid 2: de benoeming door de vergadering werkt op deze dag. De ondernemingsraad heeft daarna nog twee maanden voor bezwaar; de ondernemingskamer kan dat ongegrond verklaren.
Gelezen als een benoeming die pas werkt als die tijd ongebruikt voorbij is. -/
@[artikel "2:63g" 2]
def art2_63g_lid2_werkt (v : VoordrachtCooperatie) (op : Dag) : Bool :=
  !v.raadHoudtTegen && (v.bezwaarOROngegrond || (AlgemeneTermijnenwet.einddag v.kennisgeving (.maanden 2)).any (· < op))

/-- **Wie door de vergadering zonder raad wordt gekozen, zit pas vast na twee maanden stilte van de ondernemingsraad.** -/
theorem art2_63g_stilte : let d := Datum.nr ⟨2026, 9, 1⟩; let v : VoordrachtCooperatie := { kennisgeving := d }
    art2_63g_lid2_werkt v (Datum.nr ⟨2026, 11, 2⟩) = false ∧ art2_63g_lid2_werkt v (Datum.nr ⟨2026, 11, 3⟩) = true ∧
    art2_63g_lid2_werkt { v with bezwaarOR := some (d + 5, .ongeschikt) } (Datum.nr ⟨2027, 1, 1⟩) = false ∧
    art2_63g_lid2_werkt { v with bezwaarOR := some (d + 5, .ongeschikt), bezwaarOROngegrond := true } (Datum.nr ⟨2026, 10, 1⟩) = true ∧
    art2_63g_lid1_voorbereid 0 true false = false ∧ art2_63g_lid1_voorbereid 0 true true = true ∧ art2_63g_lid1_voorbereid 1 true true = false := by decide +kernel

/-! ## Kring van leden, goedkeuring en het ene bestuur (art. 2:63h, 2:63j en 2:63k) -/

/-- Art. 2:63h lid 2: zoveel commissarissen mogen de statuten reserveren voor een kring met ten minste de leden: hooguit twee derde. -/
@[artikel "2:63h" 2]
def art2_63h_lid2_kringToegestaan (uitKring totaal : Nat) : Bool := decide (3 * uitKring ≤ 2 * totaal)

/-- Art. 2:63j lid 3: neemt de rechtspersoon zo'n besluit, dan is daarvoor "enig besluit vereist van het bestuur": samenwerking, deelneming, investering, massaontslag en
arbeidsomstandigheden (de onderdelen d, e, f, j en k). -/
@[artikel "2:63j" 3]
def Structuurbesluit.bestuursbesluitVereist : Structuurbesluit → Bool
  | .samenwerking _ | .deelneming _ | .deelnemingWijzigen _ | .investering _ | .massaontslag _ | .arbeidsomstandigheden _ _ => true
  | _ => false

/-- **Bij een coöperatie moet het bestuur over een massaontslag zelf een besluit nemen**, zodat er iets goed te keuren valt; een directeur kan het niet stilletjes doen. Van drie zetels
mogen er twee voor leden zijn, van vier ook maar twee. -/
theorem art2_63j_bestuursbesluit : (Structuurbesluit.massaontslag true).bestuursbesluitVereist = true ∧ (Structuurbesluit.investering 5).bestuursbesluitVereist = true ∧
    Structuurbesluit.statutenwijziging.bestuursbesluitVereist = false ∧ Structuurbesluit.schuldbrieven.bestuursbesluitVereist = false ∧
    art2_63h_lid2_kringToegestaan 2 3 = true ∧ art2_63h_lid2_kringToegestaan 3 4 = false ∧ art2_63h_lid2_kringToegestaan 2 4 = true := by decide

/-- Art. 2:63k lid 2 en 3 (nog niet in werking) en 2:164a lid 3 en 4: bij één bestuur vraagt zo'n besluit de instemming van de meerderheid van de niet uitvoerende bestuurders, en kan geen
bestuurder het alleen nemen. -/
@[artikel "2:63k" 2, artikel "2:63k" 3, artikel "2:164a" 3, artikel "2:164a" 4]
def goedkeuringNietUitvoerenden (goedkeuringNodig alleenDoorEenBestuurder : Bool) (voor nietUitvoerend : Nat) : Bool :=
  !goedkeuringNodig || (!alleenDoorEenBestuurder && decide (nietUitvoerend < 2 * voor))

/-- Art. 2:63k lid 1: de grote coöperatie kan op deze dag in plaats van een raad van commissarissen niet uitvoerende bestuurders hebben. -/
@[artikel "2:63k" 1]
def art2_63k_lid1_zonderRaad (op : Datum) (takenVerdeeld : Bool) : Bool := art2_44a_inwerking.any (·.nr ≤ op.nr) && takenVerdeeld

/-- **De grote coöperatie heeft nu nog altijd een aparte raad nodig**; een grote nv kan al kiezen (art. 2:164a). -/
theorem art2_63k_nogNiet (v : Bool) : art2_63k_lid1_zonderRaad peildatum v = false := rfl

/-- **Twee van de vier niet uitvoerende bestuurders is geen meerderheid**, en een gemachtigde directeur kan een groot besluit niet op eigen houtje nemen. -/
theorem goedkeuringNietUitvoerenden_meerderheid (k : Nat) : goedkeuringNietUitvoerenden true false 2 4 = false ∧ goedkeuringNietUitvoerenden true false 3 4 = true ∧
    goedkeuringNietUitvoerenden true true 4 4 = false ∧ goedkeuringNietUitvoerenden (Structuurbesluit.anders.goedkeuringNodig false k) true 0 4 = true := by
  refine ⟨by decide, by decide, by decide, rfl⟩

/-- Art. 2:63g lid 3: ook als er geen commissarissen zijn, beslist alleen een ondernemingsraad die bevoegd is en overlegde (art. 2:63f lid 11), en is de uitspraak van de ondernemingskamer het laatste woord (lid 10). Uitkomst: (bezwaar
mogelijk, rechtsmiddel mogelijk). -/
@[artikel "2:63g" 3]
def art2_63g_lid3 (r : Radenveld) (raad : Nat) (overlegd : Bool) : Bool × Bool := (art2_63f_lid11_magBesluiten r raad overlegd, (art2_63f_procedure false true true).2.1)

/-- **Een lege raad geeft de ondernemingsraad niet meer rechten**: zonder overleg is er ook dan geen bezwaar. -/
theorem art2_63g_lid3_overleg : art2_63g_lid3 ⟨[1, 2], none⟩ 1 false = (false, false) ∧ art2_63g_lid3 ⟨[1, 2], none⟩ 1 true = (true, false) ∧ art2_63g_lid3 ⟨[1, 2], some 3⟩ 1 true = (false, false) := by decide

end Wetgeving.BurgerlijkWetboek
