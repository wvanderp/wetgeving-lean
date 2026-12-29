import Basis.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Jaarrekening

/-!
# Burgerlijk Wetboek Boek 2: microjaarrekening en uitzonderingen op consolidatie

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:408 lid 1, 2 en 4: de omstandigheden bij vrijstelling van consolidatie
van een groepsdeel. Gelijkwaardigheid en de geoorloofde latere openbaarmaking
volgen uit het toepasselijke verslaggevingsrecht. -/
@[artikel "2:408" 1, artikel "2:408" 2, artikel "2:408" 4]
structure VrijstellingGroepsdeel where
  aanvangBoekjaar : Dag
  balansdatum : Dag
  schriftelijkBezwaar : Option Dag := none
  tenMinsteTiendeLedenOfKapitaal : Bool := false
  opgenomenInGroterGeheel : Bool := false
  voldoetAanRichtlijnOfGelijkwaardig : Bool := false
  stukkenMetVerklaringInDezelfdeToegestaneTaal : Bool := false
  geoorloofdeLatereOpenbaarmaking : Option Dag := none
  gedeponeerd : Option Dag := none
  beursgenoteerdOfVergelijkbaar : Bool := false

/-- Art. 2:408 lid 1 en 4: de financiële gegevens staan in de consolidatie van
het grotere geheel, de stukken voldoen aan de vereisten en worden tijdig
gedeponeerd. Een voldoende grote minderheid mag geen tijdig bezwaar hebben gemaakt. -/
@[artikel "2:408" 1, artikel "2:408" 4]
def VrijstellingGroepsdeel.geldt (v : VrijstellingGroepsdeel) : Bool :=
  let laatsteDag := v.geoorloofdeLatereOpenbaarmaking.elim
    (Kalender.maandenLater v.balansdatum 6) (fun d => Kalender.maandenLater d 1)
  let bezwaar := v.tenMinsteTiendeLedenOfKapitaal && v.schriftelijkBezwaar.any
    (fun d => decide (v.aanvangBoekjaar ≤ d ∧ d ≤ Kalender.maandenLater v.aanvangBoekjaar 6))
  !v.beursgenoteerdOfVergelijkbaar && !bezwaar && v.opgenomenInGroterGeheel &&
    v.voldoetAanRichtlijnOfGelijkwaardig && v.stukkenMetVerklaringInDezelfdeToegestaneTaal &&
    v.gedeponeerd.any (· ≤ laatsteDag)

/-- Art. 2:408 lid 3: toepassing van de groepsvrijstelling moet in de toelichting staan. -/
@[artikel "2:408" 3]
def VrijstellingGroepsdeel.toelichtingVerplicht (v : VrijstellingGroepsdeel) (toegepast : Bool) : Bool :=
  v.geldt && toegepast

/-- Een tijdig schriftelijk bezwaar van een tiende van de leden of het kapitaal
blokkeert de vrijstelling. Ook bij volledige deponering is zij voor beursfondsen uitgesloten. -/
theorem art2_408_bezwaar :
    let v : VrijstellingGroepsdeel :=
      { aanvangBoekjaar := Datum.nr ⟨2025, 1, 1⟩, balansdatum := Datum.nr ⟨2025, 12, 31⟩,
        opgenomenInGroterGeheel := true, voldoetAanRichtlijnOfGelijkwaardig := true,
        stukkenMetVerklaringInDezelfdeToegestaneTaal := true, gedeponeerd := some (Datum.nr ⟨2026, 6, 30⟩) }
    v.toelichtingVerplicht true = true ∧
    ({ v with schriftelijkBezwaar := some (Datum.nr ⟨2025, 6, 30⟩), tenMinsteTiendeLedenOfKapitaal := true } : VrijstellingGroepsdeel).geldt = false ∧
    ({ v with beursgenoteerdOfVergelijkbaar := true } : VrijstellingGroepsdeel).geldt = false := by decide +kernel

/-- Art. 2:395a lid 2, 2:396 lid 2 en 2:397 lid 2: tel de cijfers mee van de
groepsmaatschappijen die bij consolidatie inbegrepen zouden zijn, tenzij de
rechtspersoon art. 2:408 daadwerkelijk toepast. -/
@[artikel "2:395a" 2, artikel "2:396" 2, artikel "2:397" 2]
def Jaarcijfers.metGroep (eigen : Jaarcijfers) (groep : List Jaarcijfers)
    (toegepasteVrijstelling : Option VrijstellingGroepsdeel) : Jaarcijfers :=
  if toegepasteVrijstelling.any (·.geldt) then eigen
  else groep.foldl (fun j g => ⟨j.activa + g.activa, j.nettoOmzet + g.nettoOmzet, j.werknemers + g.werknemers⟩) eigen

/-- Art. 2:395a lid 1: de actuele microgrenzen op één balansdatum in hele euro's.
Voor de activa geldt de grondslag verkrijgings- of vervaardigingsprijs. -/
@[artikel "2:395a" 1]
def Jaarcijfers.micro (j : Jaarcijfers) : Bool := j.voldoet 450000 900000 10

/-- Art. 2:395a lid 1 en 2 en 2:398 lid 1 en 7: het microregime met de actuele
grenzen. De jaarcijfers bevatten de volgens de wet mee te tellen groepscijfers. -/
@[artikel "2:395a" 1, artikel "2:395a" 2, artikel "2:398" 1, artikel "2:398" 7]
def art2_395a_microregime (openbaarBelang : Bool) (jaren : List Jaarcijfers) : Bool :=
  !openbaarBelang && tweeJaarOpRij ((jaren.head?.map (·.micro)).getD false) (jaren.map (·.micro))

/-- Art. 2:395a lid 3 en 4: de modelposten voor de beperkte balans. De bedragen
van de posten en de gegevens over geplaatst kapitaal worden afzonderlijk ingevuld. -/
@[artikel "2:395a" 3, artikel "2:395a" 4]
inductive Microbalanspost where
  | hoofdrubrieken | kostenOprichtingEnAandelenuitgifte | opgevraagdeStortingenGeplaatstKapitaal
  | eigenVermogenSamen | voorzieningen | schuldenSamenMetLooptijden
  | overlopendeBedrijfskostenNietOpgenomen | gegevensGeplaatstKapitaalNv
  deriving DecidableEq, Repr

/-- Art. 2:395a lid 3 en 4: bij weglating van de overlopende posten voor overige
bedrijfskosten wordt dat onderaan vermeld. Bij een nv komen daar de gegevens
uit art. 2:378 lid 3, tweede zin, bij. -/
@[artikel "2:395a" 3, artikel "2:395a" 4]
def art2_395a_balansposten (vorm : Rechtsvorm) (overlopendeBedrijfskostenWeggelaten : Bool) :
    List Microbalanspost :=
  [.hoofdrubrieken, .kostenOprichtingEnAandelenuitgifte, .opgevraagdeStortingenGeplaatstKapitaal, .eigenVermogenSamen,
    .voorzieningen, .schuldenSamenMetLooptijden] ++
    (if overlopendeBedrijfskostenWeggelaten then [.overlopendeBedrijfskostenNietOpgenomen] else []) ++
    (if vorm == .naamlozeVennootschap then [.gegevensGeplaatstKapitaalNv] else [])

/-- Art. 2:395a lid 5: de vereiste posten van de winst- en verliesrekening
volgens 2:377, met de wettelijke weglatingen en samentrekking. -/
@[artikel "2:395a" 5]
inductive Microresultaatpost where
  | belastingenGewoneBedrijfsuitoefening | resultaatGewoneBedrijfsuitoefeningNaBelastingen
  | nettoOmzet | overigeBedrijfsopbrengsten | lonen | kostenGrondstoffenEnHulpstoffen
  | afschrijvingenEnWaardeverminderingenSamen | overigeBedrijfskosten
  deriving DecidableEq, Repr

/-- Art. 2:395a lid 5: de beperkte winst- en verliesrekening. -/
@[artikel "2:395a" 5]
def art2_395a_resultaatposten : List Microresultaatpost :=
  [.belastingenGewoneBedrijfsuitoefening, .resultaatGewoneBedrijfsuitoefeningNaBelastingen,
    .nettoOmzet, .overigeBedrijfsopbrengsten, .lonen, .kostenGrondstoffenEnHulpstoffen,
    .afschrijvingenEnWaardeverminderingenSamen,
    .overigeBedrijfskosten]

/-- Weglating van overlopende posten leidt tot een vermelding op de balans.
De nv vermeldt bovendien gegevens over het geplaatst kapitaal, de bv hoeft dat
niet onder deze bepaling. De winst- en verliesrekening toont het resultaat. -/
theorem art2_395a_verkortePosten :
    (art2_395a_balansposten .naamlozeVennootschap true).contains .gegevensGeplaatstKapitaalNv = true ∧
    (art2_395a_balansposten .beslotenVennootschap true).contains .gegevensGeplaatstKapitaalNv = false ∧
    (art2_395a_balansposten .beslotenVennootschap true).contains .overlopendeBedrijfskostenNietOpgenomen = true ∧
    (art2_395a_balansposten .beslotenVennootschap false).contains .overlopendeBedrijfskostenNietOpgenomen = false ∧
    art2_395a_resultaatposten.contains .resultaatGewoneBedrijfsuitoefeningNaBelastingen = true := by decide

/-- Art. 2:395a lid 6: bij het microregime geldt afdeling 9 over accountantscontrole niet. -/
@[artikel "2:395a" 6]
def art2_395a_controleVereist (f : Ondernemingsfeiten) (r : Rechtsvorm)
    (openbaarBelang : Bool) (jaren : List Jaarcijfers) : Bool :=
  !art2_395a_microregime openbaarBelang jaren &&
    art2_393_controleplicht f r (rechtspersoonGrootte openbaarBelang jaren)

/-- Art. 2:395a lid 7: de rechtspersoon die fiscale grondslagen kiest past alle voor
hem geldende fiscale grondslagen toe en vermeldt die keuze in de toelichting. -/
@[artikel "2:395a" 7]
def art2_395a_fiscaleGrondslagenToegestaan (alleToegepast inToelichting : Bool) : Bool :=
  alleToegepast && inToelichting

/-- Art. 2:395a lid 8: in het microregime is de publicatieplicht beperkt tot de
overeenkomstig lid 3 en 4 beperkte balans. -/
@[artikel "2:395a" 8]
def art2_395a_verkorteBalans (openbaarBelang : Bool) (jaren : List Jaarcijfers)
    (gewoneStukken : List Jaarrekeningstuk) : List Jaarrekeningstuk :=
  if art2_395a_microregime openbaarBelang jaren then [.balans] else gewoneStukken

/-- Tien werknemers of één euro extra kan doorslaggevend zijn voor de microgrens.
Een organisatie van openbaar belang moet ook bij microcijfers de gewone stukken publiceren. -/
theorem art2_395a_grenzen :
    (Jaarcijfers.mk 450001 900000 9).micro = true ∧
    (Jaarcijfers.mk 450001 900000 10).micro = false ∧
    (Jaarcijfers.mk 450001 900001 9).micro = false ∧
    art2_395a_verkorteBalans false [⟨450000, 900000, 10⟩] [.balans, .winstEnVerliesrekening] = [.balans] ∧
    art2_395a_verkorteBalans true [⟨450000, 900000, 10⟩] [.balans, .winstEnVerliesrekening] = [.balans, .winstEnVerliesrekening] ∧
    art2_395a_controleVereist {} .beslotenVennootschap false [⟨450000, 900000, 10⟩] = false ∧
    art2_395a_fiscaleGrondslagenToegestaan true false = false := by decide

/-- Het meetellen van een groepsmaatschappij kan de microgrenzen doen overschrijden.
Een rechtspersoon die de geldige groepsvrijstelling toepast, telt deze cijfers niet mee. -/
theorem art2_395a_groepscijfers :
    let eigen : Jaarcijfers := ⟨450000, 900000, 10⟩
    let dochter : Jaarcijfers := ⟨1, 1, 1⟩
    let vrijstelling : VrijstellingGroepsdeel :=
      { aanvangBoekjaar := 1, balansdatum := 10, gedeponeerd := some 10,
        opgenomenInGroterGeheel := true, voldoetAanRichtlijnOfGelijkwaardig := true,
        stukkenMetVerklaringInDezelfdeToegestaneTaal := true }
    (eigen.metGroep [dochter] none).micro = false ∧
    (eigen.metGroep [dochter] (some vrijstelling)).micro = true := by decide +kernel

/-- Art. 2:407 lid 1: de gegevens van een maatschappij kunnen buiten de
consolidatie blijven als de groep van weggelaten maatschappijen gezamenlijk
verwaarloosbaar is, de nodige gegevens onevenredig moeilijk te verkrijgen zijn
of het belang uitsluitend wordt gehouden om het te vervreemden. -/
@[artikel "2:407" 1]
def art2_407_lid1_magWeglaten (gezamenlijkVerwaarloosbaar onevenredigeKostenOfGroteVertraging
    alleenVoorVervreemding : Bool) : Bool :=
  gezamenlijkVerwaarloosbaar || onevenredigeKostenOfGroteVertraging || alleenVoorVervreemding

/-- Art. 2:407 lid 2: de consolidatie kan volledig achterwege blijven bij kleine
groepscijfers, zonder organisatie van openbaar belang in de consolidatie en zonder
tijdig schriftelijk bezwaar van de algemene vergadering. -/
@[artikel "2:407" 2]
def art2_407_lid2_magAfzien (geconsolideerd : Jaarcijfers)
    (openbaarBelangInGroep : Bool) (beginBoekjaar : Dag) (schriftelijkBezwaar : Option Dag) : Bool :=
  geconsolideerd.klein && !openbaarBelangInGroep &&
    !(schriftelijkBezwaar.any (fun d => decide (beginBoekjaar ≤ d ∧ d ≤ Kalender.maandenLater beginBoekjaar 6)))

/-- Art. 2:407 lid 3: bij de genoemde samenwerkingsregeling mogen eigen gegevens
buiten de consolidatie blijven als de rechtspersoon zich tot beheer en financiering
beperkt en art. 2:389 in zijn balans toepast. -/
@[artikel "2:407" 3]
def art2_407_lid3_eigenGegevensWeglaten (samenwerkingZonderConsolidatiePartner
    alleenBeheerEnFinanciering pastArt389Toe : Bool) : Bool :=
  samenwerkingZonderConsolidatiePartner && alleenBeheerEnFinanciering && pastArt389Toe

/-- De uitzondering voor kleine cijfers volgt de twee-uit-drienorm van art. 2:396.
Een organisatie van openbaar belang verhindert de vrijstelling ook bij kleine cijfers. -/
theorem art2_407_lid2_geenVrijstelling (j : Jaarcijfers) (d : Dag) :
    art2_407_lid2_magAfzien j false d none = j.klein ∧
    art2_407_lid2_magAfzien j true d none = false ∧
    art2_407_lid1_magWeglaten false true false = true ∧
    art2_407_lid3_eigenGegevensWeglaten true true false = false := by
  simp [art2_407_lid2_magAfzien, art2_407_lid1_magWeglaten, art2_407_lid3_eigenGegevensWeglaten]

end Wetgeving.BurgerlijkWetboek
