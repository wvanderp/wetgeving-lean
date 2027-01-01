import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 7: weer aan het werk na ziekte, en ontslag op staande voet (art. 7:658a, 7:677 en 7:678)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De vergoedingen van art. 7:677 lid 2–6 en de redenen voor de werknemer (art. 7:679) zijn niet uitgewerkt.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Weer aan het werk (art. 7:658a) -/

/-- De stand van zaken bij een zieke werknemer. -/
@[artikel "7:658a" 1]
structure Ziektegeval where
  /-- Hij is door ziekte verhinderd "de bedongen arbeid te verrichten". -/
  ziekVoorEigenWerk : Bool
  /-- Het staat vast dat hij zijn eigen werk niet meer kan doen. -/
  eigenWerkUitgesloten : Bool := false
  /-- Het staat ook vast dat in het bedrijf "geen andere passende arbeid voorhanden is". Zolang dat niet is uitgezocht, is dit `false`. -/
  geenAnderWerkInBedrijf : Bool := false
  /-- Het tijdvak waarin hij recht heeft op loon loopt nog (art. 7:629, WAO 71a lid 9 of WIA 25 lid 9); `Ziekteverzuim.ziektegeval` rekent het uit. -/
  loontijdvak : Bool := true
  /-- Hij heeft de AOW-leeftijd bereikt. -/
  aowLeeftijd : Bool := false
  deriving DecidableEq, Repr

/-- Waar de werkgever de inschakeling moet bevorderen. -/
@[artikel "7:658a" 1]
inductive Spoor where
  | eigenBedrijf | andereWerkgever
  deriving DecidableEq, Repr

/-- Art. 7:658a lid 1: de taak van de werkgever. Een ander bedrijf komt pas in beeld als het eigen bedrijf niets meer te bieden heeft, en niet na de AOW-leeftijd. -/
@[artikel "7:658a" 1]
def Ziektegeval.taak (z : Ziektegeval) : List Spoor :=
  if !z.ziekVoorEigenWerk then [] else .eigenBedrijf ::
    if z.eigenWerkUitgesloten && z.geenAnderWerkInBedrijf && z.loontijdvak && !z.aowLeeftijd then [.andereWerkgever] else []

/-- Art. 7:658a lid 4: passende arbeid: berekend voor "de krachten en bekwaamheden van de werknemer", tenzij aanvaarding niet van hem kan worden gevergd. -/
@[artikel "7:658a" 4]
def art7_658a_lid4_passend (voorKrachtenEnBekwaamheden nietTeVergen : Bool) : Bool := voorKrachtenEnBekwaamheden && !nietTeVergen

/-- **Kan de werknemer in het bedrijf iets anders doen, dan hoeft de werkgever niet buiten te zoeken.** Bij een zieke AOW'er ook niet. -/
theorem art7_658a_tweedeSpoor (z : Ziektegeval) (h : z.geenAnderWerkInBedrijf = false ∨ z.aowLeeftijd = true) : z.taak.contains .andereWerkgever = false := by
  obtain ⟨a, b, c, d, e⟩ := z
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all <;> decide

/-- Werk waar iemand om sociale redenen niet toe te dwingen is, telt niet als aanbod. -/
theorem art7_658a_passend (k : Bool) : art7_658a_lid4_passend k true = false ∧ art7_658a_lid4_passend true false = true := by cases k <;> decide

/-! ## Ontslag op staande voet (art. 7:677 en 7:678) -/

/-- De voorbeelden van een dringende reden voor de werkgever (art. 7:678 lid 2). -/
@[artikel "7:678" 2]
inductive OntslagredenWerkgever where
  /-- a -/ | valseGetuigschriften
  /-- b -/ | ernstigOngeschikt
  /-- c -/ | dronkenschap (gewaarschuwd : Bool)
  /-- d -/ | diefstalOfAnderMisdrijf
  /-- e -/ | mishandelingBeledigingBedreiging
  /-- f -/ | verleidingTotStrafbaars
  /-- g en h: eigendom van de werkgever beschadigen, of zichzelf of anderen in ernstig gevaar brengen. -/
  | schadeOfGevaar (opzettelijk roekeloos gewaarschuwd : Bool)
  /-- i -/ | geheimSchenden
  /-- j -/ | hardnekkigeWeigering
  /-- k -/ | groveVeronachtzaming
  /-- l -/ | zichzelfOnbekwaamMaken
  deriving DecidableEq, Repr

/-- Art. 7:678 lid 2: het voorbeeld doet zich voor. Bij c is een waarschuwing nodig, bij g en h alleen als er geen opzet is. -/
@[artikel "7:678" 2]
def OntslagredenWerkgever.vervuld : OntslagredenWerkgever → Bool
  | .dronkenschap w => w
  | .schadeOfGevaar o r w => o || (r && w)
  | _ => true

/-- Art. 7:678 lid 1 en 2: een dringende reden voor de werkgever. De voorbeelden "kunnen" een reden zijn; het blijft de vraag of van de werkgever "redelijkerwijze niet kan
gevergd worden" dat hij doorgaat. Ook iets buiten de lijst (`none`) kan. -/
@[artikel "7:678" 1, artikel "7:678" 2]
def art7_678_dringend (reden : Option OntslagredenWerkgever) (nietTeVergen : Bool) : Bool := nietTeVergen && reden.all (·.vervuld)

/-- Een opzegging om een dringende reden. -/
@[artikel "7:677" 1]
structure OpzeggingOpStaandeVoet where
  dringendeReden : Bool
  /-- "onverwijld op te zeggen" -/
  onverwijldOpgezegd : Bool
  /-- "onder onverwijlde mededeling van die reden aan de wederpartij" -/
  redenOnverwijldGemeld : Bool
  deriving DecidableEq, Repr

/-- Art. 7:677 lid 1: de opzegging voldoet. -/
@[artikel "7:677" 1]
def OpzeggingOpStaandeVoet.terecht (o : OpzeggingOpStaandeVoet) : Bool := o.dringendeReden && o.onverwijldOpgezegd && o.redenOnverwijldGemeld

/-- Art. 7:677 lid 7 en 7:678 lid 3: een beding dat de bevoegdheid uitsluit of beperkt, of dat de werkgever laat beslissen of er een dringende reden is, is nietig. -/
@[artikel "7:677" 7, artikel "7:678" 3]
def ontslagbedingNietig (beperktBevoegdheid werkgeverBeslist : Bool) : Bool := beperktBevoegdheid || werkgeverBeslist

/-- **Een werkgever die een week wacht, is te laat, hoe erg de diefstal ook was.** En de eerste keer dronken op het werk is zonder waarschuwing geen reden uit de lijst. -/
theorem art7_677_telaat (d m v : Bool) : (OpzeggingOpStaandeVoet.mk (art7_678_dringend (some .diefstalOfAnderMisdrijf) d) false m).terecht = false ∧
    art7_678_dringend (some (.dronkenschap false)) v = false := by cases d <;> cases m <;> cases v <;> decide

/-- **Roekeloos is pas na een waarschuwing een reden, opzet meteen.** -/
theorem art7_678_roekeloos (r w : Bool) : (OntslagredenWerkgever.schadeOfGevaar false true false).vervuld = false ∧
    (OntslagredenWerkgever.schadeOfGevaar false true true).vervuld = true ∧ (OntslagredenWerkgever.schadeOfGevaar true r w).vervuld = true := by
  cases r <;> cases w <;> decide

/-- De werkgever kan zich niet zelf tot rechter over het ontslag maken. -/
theorem ontslagbeding_werkgever (b : Bool) : ontslagbedingNietig b true = true ∧ ontslagbedingNietig false false = false := by cases b <;> decide

end Wetgeving.BurgerlijkWetboek
