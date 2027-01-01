import Wetgeving.Rijk.Arbeidsomstandighedenwet.H02.Beleid
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Bijstand
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H07.Overtredingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidReintegratie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidVeiligheid
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Behandeling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ZiekteEnOntslag

/-!
# De Arbeidsomstandighedenwet en het Burgerlijk Wetboek: de zieke werknemer en schade in het werk

Art. 4 bouwt voort op de taak van art. 7:658a BW, en art. 14 lid 7 zet een deel van het medisch geheim van art. 7:457 en 7:464 BW opzij. Wie de werkgever volgens art. 13, 14 en 14a bijstaat, geeft volgens
art. 7:658a lid 5 BW gegevens aan het re-integratiebedrijf.

Gekozen lezing bij art. 7:658 BW: een maatregel die art. 3 lid 1 onder b voorschrijft, is ook "redelijkerwijs nodig" in de zin van art. 7:658 lid 1 BW. Andere lezing: de rechter beoordeelt dat los van de Arbeidsomstandighedenwet, en een overtreding is daarvoor
alleen een aanwijzing.
-/

namespace Wetgeving.Arbeidsomstandighedenwet

open BurgerlijkWetboek (Werkgeversgrond Veiligheidsbeding Afspraakbron Ziektegeval Behandeling art7_464_lid2_eersteKennis Eigenrisicogeval Gegevensverstrekker Reintegratiegegeven Veiligheidszorg Werkschade art7_658_lid1_nagekomen art7_658_geldt voorbeeldval voorbeelddienstverband voorbeeldzzp bewezenStelling)

/-- **De werkplek aanpassen en iemand weer aan het werk helpen horen bij elkaar.** De gewone werkgever heeft allebei de plichten of geen van beide. -/
theorem art4_naast7_658a (z : Ziektegeval) :
    (Aanpassingsrelatie.werkgever (.arbeidsovereenkomst false)).aanpassen z.ziekVoorEigenWerk = z.taak.contains .eigenBedrijf := by
  obtain ⟨a, b, c, d, e⟩ := z
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- **Een uitzendbureau moet zijn zieke uitzendkracht weer aan het werk helpen, maar hoeft de werkplek niet aan te passen.** Art. 7:658a BW kijkt naar de arbeidsovereenkomst;
voor deze wet is een uitlener geen werkgever. De inlener hoeft het ook niet. -/
theorem uitzendkracht_halvePlicht (z : Ziektegeval) (h : z.ziekVoorEigenWerk = true) : z.taak.contains .eigenBedrijf = true ∧
    (Aanpassingsrelatie.werkgever (.arbeidsovereenkomst true)).aanpassen z.ziekVoorEigenWerk = false ∧
    (Aanpassingsrelatie.werkgever .ingeleend).aanpassen z.ziekVoorEigenWerk = false := by
  refine ⟨by simp [Ziektegeval.taak, h], by simp [Aanpassingsrelatie.aanpassen], rfl⟩

/-- Art. 4 lid 2: de verhouding tussen een eigenrisicodrager en deze persoon. De wet vraagt een groep van art. 29 lid 2 onder a, b of c Ziektewet, en dat hij "laatstelijk tot de eigenrisicodrager in dienstbetrekking stond". Gekozen lezing: ook een verhouding die volgens art. 4 of 5 Ziektewet als dienstbetrekking geldt, telt mee, want onderdeel a gaat juist daarover. Andere lezing: alleen een echte dienstbetrekking; dan heeft onderdeel a geen betekenis. -/
@[artikel "4" 2]
def aanpassingBijZiekengeld (e : Eigenrisicogeval) (op : Dag) : Aanpassingsrelatie := .eigenrisicodrager (e.groep != .ander && e.band != .geen && e.inPeriode op)

/-- **Had iemand een arbeidsovereenkomst, dan heeft de eigenrisicodrager allebei de plichten of geen van beide**: de werkplek aanpassen (art. 4 lid 2) en de zieke weer aan het werk helpen (art. 7:658a lid 6 BW). -/
theorem art4_lid2_naast7_658a (e : Eigenrisicogeval) (op : Dag) (h : e.band = .arbeidsovereenkomst) :
    (aanpassingBijZiekengeld e op).aanpassen e.toestand.ziekVoorEigenWerk = (e.ziektegeval op).taak.contains .eigenBedrijf := by
  cases hz : e.toestand.ziekVoorEigenWerk <;> cases hg : e.groep <;> cases hp : e.inPeriode op <;> simp [aanpassingBijZiekengeld, Aanpassingsrelatie.aanpassen, Eigenrisicogeval.ziektegeval, Eigenrisicogeval.geldt, Ziektegeval.taak, h, hz, hg, hp]

/-- **Voor een betaalde stagiair moet de eigenrisicodrager de werkplek aanpassen, maar de taak van het Burgerlijk Wetboek geldt naar de letter niet.** Zijn stage geldt als dienstbetrekking, en dat is genoeg voor art. 4 lid 2; art. 7:658a lid 6 BW eist een arbeidsovereenkomst. De eigenrisicodrager moet hem wel begeleiden volgens art. 63a lid 1 Ziektewet,
met een plan van aanpak (art. 26 lid 2 WIA); die plicht staat nog niet in Lean. Werkte hij het laatst voor een ander, of is hij niet ziek, dan geldt geen van beide. -/
theorem stagiair_geenTaakBW : let e : Eigenrisicogeval := { groep := .a, band := .andereDienstbetrekking, ziekengeldVan := 100, ziekengeldTotEnMet := 500 }; let a (e : Eigenrisicogeval) (d : Dag) := (aanpassingBijZiekengeld e d).aanpassen e.toestand.ziekVoorEigenWerk
    a e 100 = true ∧ a e 500 = true ∧ a e 99 = false ∧ a e 501 = false ∧ (e.ziektegeval 100).taak = [] ∧ a { e with band := .geen } 100 = false ∧ a { e with groep := .ander } 100 = false ∧ a { e with toestand := { ziekVoorEigenWerk := false } } 100 = false := by decide

/-- Wie de werkgever volgens art. 13 bijstaat, als verstrekker in de zin van art. 7:658a lid 5 BW. Doet de werkgever het zelf (lid 10), dan is hij dat als werkgever. -/
@[artikel "13" 1, artikel "13" 2, artikel "13" 3, artikel "13" 10]
def Bijstandverlener.verstrekker : Bijstandverlener → Gegevensverstrekker
  | .werkgeverZelf => .werkgever
  | .eigenWerknemers | .gemengd | .extern => .preventiemedewerker

/-- Wie bij de taken van art. 14 bijstaat, als verstrekker. Zonder certificaat of inschrijving is hij geen deskundige van art. 14. -/
@[artikel "14" 1]
def Arbodeskundige.verstrekker (d : Arbodeskundige) : Gegevensverstrekker := if d.bevoegd then .arbodeskundige else .ander

/-- Een arbodienst van art. 14a, als verstrekker. Van binnen (lid 2) of van buiten het bedrijf (lid 3), een certificaat is altijd nodig. -/
@[artikel "14a" 2, artikel "14a" 3]
def Arbodienst.verstrekker (a : Arbodienst) : Gegevensverstrekker := if a.certificaat then .arbodienst else .ander

/-- **Preventiemedewerker, bedrijfsarts en arbodienst geven het re-integratiebedrijf wat het nodig heeft, iemand zonder certificaat of inschrijving niet.** Ook het burgerservicenummer hoort erbij, dat de bedrijfsarts bij de begeleiding van zieken mag gebruiken (art. 14 lid 6), maar niet bij een keuring. -/
theorem art7_658a_lid5_bijstand (b : Bijstandverlener) (d : Arbodeskundige) (a : Arbodienst) (g : Reintegratiegegeven) (h : Gegevensverstrekker.werkgever.verstrekt true g = true) :
    b.verstrekker.verstrekt true g = true ∧ d.verstrekker.verstrekt true g = d.bevoegd ∧ a.verstrekker.verstrekt true g = a.certificaat ∧ Arbotaak.verzuimbegeleiding.burgerservicenummer = true ∧ (Arbotaak.aanstellingskeuring true).burgerservicenummer = false := by
  have hw : ∀ w : Gegevensverstrekker, w ≠ .ander → w.verstrekt true g = true := fun w hn => by cases w <;> first | exact h | exact absurd rfl hn
  refine ⟨hw _ (by cases b <;> decide), ?_, ?_, rfl, rfl⟩
  · unfold Arbodeskundige.verstrekker
    cases d.bevoegd
    · rfl
    · exact hw _ (by decide)
  · unfold Arbodienst.verstrekker
    cases a.certificaat
    · rfl
    · exact hw _ (by decide)

/-! ## Schade in het werk (art. 7:658 van het Burgerlijk Wetboek) -/

/-- Een maatregel tegen gevaar nummer `n`, als zorg in de zin van art. 7:658 lid 1 BW. -/
@[artikel "3" 1]
def Maatregel.zorg (m : Maatregel) (n : Nat) : Veiligheidszorg := ⟨.maatregel, 4 * n + m.rang⟩

/-- De zorg waarin deze maatregel voorziet, als zij doeltreffend is: die van haarzelf en van elke minder goede maatregel tegen hetzelfde gevaar. Is het gevaar bij de bron weggenomen, dan is een masker niet meer nodig; is het alleen beperkt, dan is de rest een ander gevaar, met een ander nummer. -/
@[artikel "3" 1]
def Maatregel.dekt (m : Maatregel) (n : Nat) (doeltreffend : Bool) : List Veiligheidszorg := if doeltreffend then ([.bron, .collectief, .individueel, .beschermingsmiddel].filter fun x : Maatregel => decide (m.rang ≤ x.rang)).map (·.zorg n) else []

/-- **Een slechtere maatregel dan kon worden gevergd, of een die niet werkt, is ook een tekort tegenover de werknemer; een betere niet.** De grens is die van art. 3 lid 1 onder b. Een maatregel tegen een ander gevaar helpt niet. -/
theorem art3_naast7_658 (t : Maatregel → Bool) (m : Maatregel) (n : Nat) (d : Bool) : art7_658_lid1_nagekomen [(Maatregel.vereist t).zorg n] (m.dekt n d) = m.goedGenoeg t d ∧ art7_658_lid1_nagekomen [(Maatregel.vereist t).zorg n] (m.dekt (n + 1) d) = false := by
  unfold Maatregel.goedGenoeg
  cases d
  · exact ⟨rfl, rfl⟩
  cases Maatregel.vereist t <;> cases m <;> simp [art7_658_lid1_nagekomen, Maatregel.dekt, Maatregel.zorg, Maatregel.rang] <;> omega

/-- Schade door gevaar nummer `n`, waartegen de werkgever bewijsbaar maatregel `m` nam. -/
def schadeNaMaatregel (t : Maatregel → Bool) (m : Maatregel) (n : Nat) (doeltreffend : Bool := true) : Werkschade := { voorbeeldval with nodig := [(Maatregel.vereist t).zorg n], gesteld := (m.dekt n doeltreffend).map (·, bewezenStelling) }

/-- **De werkgever is aansprakelijk als zijn maatregel niet werkte of slechter was dan kon worden gevergd, en anders niet.** -/
theorem aansprakelijk_naMaatregel (t : Maatregel → Bool) (m : Maatregel) (n : Nat) (d : Bool) : (schadeNaMaatregel t m n d).aansprakelijk (some voorbeelddienstverband) false = !m.goedGenoeg t d := by
  rw [← (art3_naast7_658 t m n d).1]
  have hz : (schadeNaMaatregel t m n d).zorgAangetoond = art7_658_lid1_nagekomen [(Maatregel.vereist t).zorg n] (m.dekt n d) := by cases d <;> cases m <;> rfl
  unfold Werkschade.aansprakelijk
  rw [hz]
  cases art7_658_lid1_nagekomen [(Maatregel.vereist t).zorg n] (m.dekt n d) <;> rfl

/-- **Maskers uitdelen waar afzuiging kan worden gevergd, kost de werkgever de schade van de zieke werknemer**, ook als hij bewijst dat iedereen een masker kreeg. Zijn beleid voldoet dan ook niet aan art. 3. Was er niets beters mogelijk, dan is hij met goede maskers niet aansprakelijk, en met afzuiging die werkt ook niet. -/
theorem maskers_aansprakelijk (t : Maatregel → Bool) (n : Nat) :
    (t .collectief = true → (schadeNaMaatregel t .beschermingsmiddel n).aansprakelijk (some voorbeelddienstverband) false = true ∧ ∀ (a : Arbobeleid) s, ⟨t, .beschermingsmiddel, true⟩ ∈ a.gevaren → a.voldoet s = false) ∧
    (schadeNaMaatregel (fun _ => false) .beschermingsmiddel n).aansprakelijk (some voorbeelddienstverband) false = false ∧ (schadeNaMaatregel (fun _ => false) .collectief n).aansprakelijk (some voorbeelddienstverband) false = false ∧
    (schadeNaMaatregel (fun _ => false) .collectief n false).aansprakelijk (some voorbeelddienstverband) false = true := by
  refine ⟨fun h => ⟨?_, fun a s hm => maskers_ipvAfzuiging a s t true h hm⟩, ?_, ?_, ?_⟩
  · rw [aansprakelijk_naMaatregel]
    unfold Maatregel.goedGenoeg
    cases hv : Maatregel.vereist t <;> first | rfl | exact absurd ((beschermingsmiddel_laatst t).1 hv).2.1 (by simp [h])
  all_goals rw [aansprakelijk_naMaatregel]; rfl

/-- **Veiligheidsschoenen laten betalen door de werknemer botst met allebei de wetten**: art. 44 verbiedt het, en een beding daarover is volgens art. 7:658 lid 3 BW vernietigbaar, ook in een cao. -/
theorem art44_naast7_658 (g : Werkgeversgrond) (b : Afspraakbron) (n : Nat) : art44_inOrde (n + 1) = false ∧ Veiligheidsbeding.zorgVoorWerknemer.geldigheid g (some voorbeelddienstverband) false b = .vernietigbaar := by
  refine ⟨by simp [art44_inOrde], ?_⟩
  cases b <;> rfl

/-- **Ook een uitzendkracht hoeft zijn veiligheidsschoenen bij de inlener niet te betalen, maar dat volgt alleen uit art. 44**: voor deze wet is hij werknemer van de inlener. Art. 7:658 lid 3 BW verbiedt zo'n beding met de inlener niet, want zij hebben geen arbeidsovereenkomst. Voor een echte zzp'er geldt ook art. 44 niet. -/
theorem art44_uitzendkracht (g : Werkgeversgrond) (b : Afspraakbron) (n : Nat) : art1_werknemer .ingeleend = true ∧ art44_inOrde (n + 1) = false ∧ Veiligheidsbeding.zorgVoorWerknemer.geldigheid g none true b = .geldig ∧ art1_werknemer .zelfstandige = false := by
  refine ⟨rfl, by simp [art44_inOrde], ?_, rfl⟩
  cases b <;> rfl

/-- **De twee wetten beschermen niet dezelfde mensen.** De inlener is voor allebei verantwoordelijk voor een uitzendkracht. Het uitzendbureau is voor de Arbeidsomstandighedenwet geen werkgever, maar betaalt wel de schade. Een zelfstandige is voor die wet geen werknemer, maar kan volgens art. 7:658 lid 4 BW wel zijn
schade verhalen op het bedrijf dat hem inschakelt. -/
theorem art1_naast7_658 (b : Bool) : art1_werknemer .ingeleend = true ∧ art7_658_geldt none true = true ∧ art1_werknemer (.arbeidsovereenkomst true) = false ∧ art7_658_geldt (some voorbeelddienstverband) b = true ∧ art1_werknemer .zelfstandige = false ∧ art7_658_geldt (some voorbeeldzzp) true = true := by
  cases b <;> decide

/-- Werk van een bedrijfsarts voor de werkgever: een medische beoordeling of begeleiding in opdracht van een ander (art. 7:446 lid 4 BW). -/
def werkBedrijfsarts : Behandeling := { keuring := some { verband := .arbeidOfWerkzaamheden } }

/-- Art. 14 lid 7: geldt art. 7:457 BW, via art. 7:464 BW, voor de bedrijfsarts bij deze taak? -/
@[artikel "14" 7]
def Arbotaak.geheimBW (t : Arbotaak) : Bool := !t.geheimhoudingBWOpzij && werkBedrijfsarts.geheim false

/-- Art. 14 lid 7: mag de werknemer de uitslag als eerste horen (art. 7:464 lid 2 onder b BW)? -/
@[artikel "14" 7]
def Arbotaak.eersteKennis (t : Arbotaak) (wilUitslag bestaandeVerhouding : Bool) : Bool :=
  !t.geheimhoudingBWOpzij && art7_464_lid2_eersteKennis werkBedrijfsarts wilUitslag bestaandeVerhouding

/-- **Alleen bij de begeleiding van zieken wijkt het geheim van het Burgerlijk Wetboek.** Bij een keuring en op het spreekuur geldt het, al is er geen
behandelingsovereenkomst. -/
theorem art14_lid7_geheim (t : Arbotaak) : (t.geheimBW = true ↔ t ≠ .verzuimbegeleiding) ∧ werkBedrijfsarts.behandelingsovereenkomst = false ∧
    t.geheimBW = (!t.geheimhoudingBWOpzij && Behandeling.geheim { keuring := some { verband := .arbeidOfWerkzaamheden } } false) := by
  refine ⟨?_, by decide, rfl⟩
  have hw : werkBedrijfsarts.geheim false = true := by decide
  have := (spreekuur_geheim t).1
  cases h : t.geheimhoudingBWOpzij <;> simp_all [Arbotaak.geheimBW]

/-- **Een sollicitant kan de uitslag van zijn aanstellingskeuring tegenhouden, een zieke werknemer het advies aan zijn baas niet.** -/
theorem art14_lid7_eersteKennis (l b : Bool) : (Arbotaak.aanstellingskeuring l).eersteKennis true false = true ∧ Arbotaak.verzuimbegeleiding.eersteKennis true b = false := by
  cases l <;> cases b <;> decide

end Wetgeving.Arbeidsomstandighedenwet
