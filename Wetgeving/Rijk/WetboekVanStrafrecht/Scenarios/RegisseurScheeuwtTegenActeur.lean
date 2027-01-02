import Wetgeving.Europa.AVG.H03.Informatie
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H01.Begrippen
import Wetgeving.Rijk.Auteurswet.H02.Straf
import Wetgeving.Rijk.WetboekVanStrafrecht.Samenhang.HeimelijkOpnemen
import Wetgeving.Rijk.WetOpDeNaburigeRechten.H02.Uitvoering
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04a.Instemming

/-!
# Scenario: een regisseur schreeuwt tegen een acteur, en iemand filmt het

In een besloten repetitielokaal scheldt de regisseur een acteur uit. Een collega filmt het met een telefoon, met geluid. Mag dat, en maakt het uit wie filmt?

Het maakt veel uit. De acteur zit in het gesprek en mag het geluid altijd opnemen. De collega zit er niet in. En voor het beeld telt of het heimelijk is en of er een goede reden voor was, zoals
bewijs van wangedrag. Dat laatste is een oordeel van de rechter; het staat hier als `wederrechtelijk`.

Artikelen: 139a, 139b, 139e en 139f Sr, 1 Arbeidsomstandighedenwet, 27 WOR, 17 AVG, 35 Auteurswet, 2 Wet op de naburige rechten. De personen zijn verzonnen.
-/

namespace Wetgeving.WetboekVanStrafrecht.Scenarios.RegisseurScheeuwtTegenActeur

/-- Een opname in het repetitielokaal met een telefoon. -/
def opname (rol : Gespreksrol) (openlijk wederrechtelijk : Bool) : Opname where
  beeld := some { plaats := .besloten, camera := .inDeHand, kenbaar := openlijk, wederrechtelijk }
  geluid := some { rol, besloten := true, heimelijk := !openlijk }

/-- De collega filmt stiekem en heeft geen goede reden: twee misdrijven, een voor het beeld en een voor het geluid. Filmt de acteur zelf stiekem, dan blijft alleen het beeld over. -/
theorem uitkomst (l : Lezing441b) : (opname .buitenstaander false true).strafbaar l = [art139f, art139a] ∧
    (opname .deelnemer false true).strafbaar l = [art139f] := by cases l <;> decide

/-- **Variatie: openlijk.** De acteur die zijn telefoon zichtbaar omhooghoudt, doet niets strafbaars. De collega nog wel: het geluid van andermans gesprek in een besloten lokaal mag hij niet opnemen, ook niet
openlijk, tenzij wie het lokaal gebruikt dat goedvindt. -/
theorem openlijk (l : Lezing441b) : (opname .deelnemer true true).strafbaar l = [] ∧ (opname .buitenstaander true true).strafbaar l = [art139a] ∧
    ({ rol := .buitenstaander, besloten := true, heimelijk := false, opGezagGebruiker := true } : Geluid).strafbaar = [] := by cases l <;> decide

/-- **Variatie: als bewijs.** Vindt de rechter de film een gerechtvaardigd bewijs van wangedrag, dan is het beeld niet wederrechtelijk. De acteur gaat dan vrijuit. De collega blijft strafbaar voor het geluid, want
art. 139a kent geen "wederrechtelijk" (alleen een strafuitsluitingsgrond kan hem nog helpen). Filmt hij in opdracht van de acteur, dan gaat ook hij vrijuit. -/
theorem alsBewijs (l : Lezing441b) : (opname .deelnemer false false).strafbaar l = [] ∧ (opname .buitenstaander false false).strafbaar l = [art139a] ∧
    (opname .inOpdrachtVanDeelnemer false false).strafbaar l = [] := by cases l <;> decide

/-- **Wat de acteur het veiligst doet: alleen geluid.** Dat mag altijd, stiekem of niet, met of zonder goede reden. -/
theorem alleenGeluid (l : Lezing441b) (h w : Bool) : ({ geluid := some { rol := .deelnemer, besloten := true, heimelijk := h, wederrechtelijk := w } } : Opname).strafbaar l = [] :=
  (geluidWel_beeldNiet l .inDeHand _ rfl).1

/-- **Variatie: buiten op de set.** Op straat hoort iedereen het geschreeuw. De collega die zichtbaar met de telefoon in de hand filmt, is niet strafbaar; neemt hij het geluid stiekem op, dan wel. -/
theorem opStraat (l : Lezing441b) : let buiten (heimelijk : Bool) : Opname :=
      { beeld := some { plaats := .publiek, camera := .inDeHand, kenbaar := !heimelijk }, geluid := some { rol := .buitenstaander, besloten := false, heimelijk } }
    (buiten false).strafbaar l = [] ∧ (buiten true).strafbaar l = [art139b] := by cases l <;> decide

/-- **Variatie: de acteur speelt door.** Zolang er wordt geschreeuwd is er geen optreden. Neemt de collega ook de scène op, dan is de toestemming van de acteur nodig, ook als hij de film voor zichzelf houdt. -/
theorem deScene : WetOpDeNaburigeRechten.inbreuk .geen .opnemen false true = false ∧ WetOpDeNaburigeRechten.inbreuk .werk .opnemen false true = true ∧
    WetOpDeNaburigeRechten.inbreuk .werk .opnemen true true = false := by decide

/-- **Variatie: online gezet.** De regisseur staat herkenbaar in beeld en gaf geen opdracht voor de film. Zijn belang wordt afgewogen: wint het, dan is het tonen strafbaar, en anders niet. De geluidsopname van de
collega mag hoe dan ook niet worden gedeeld, want zij is wederrechtelijk gemaakt; die van de acteur wel. -/
theorem online (belang : Bool) : (Auteurswet.art35_straf (.zonderOpdracht belang) true).isSome = belang ∧
    art139e_vervuld (uitWederrechtelijkAfluisteren := true) true false true false = true ∧
    art139e_vervuld (uitWederrechtelijkAfluisteren := false) true false true false = false := by cases belang <;> decide

/-- **Variatie: de producent.** Schelden is agressie op het werk, en daar moet een werkgever beleid tegen voeren. Hangt hij daarvoor camera's op, dan is dat een personeelsvolgsysteem waarvoor de ondernemingsraad moet
instemmen; doet hij het stiekem, dan is het ook strafbaar. -/
theorem producent (l : Lezing441b) : Arbeidsomstandighedenwet.Belastingfactor.agressieOfGeweld.psychosociaal = true ∧
    ({ onderwerp := .personeelsvolgsysteem } : WetOpDeOndernemingsraden.Regelingsbesluit).instemmingNodig = true ∧
    ({ plaats := .besloten, camera := .vast } : Beeld).strafbaar l = [art139f] := by cases l <;> decide

/-- **De regisseur eist dat de film wordt gewist.** Ook als zij onrechtmatig is gemaakt, mag de acteur haar houden zolang hij haar nodig heeft voor zijn rechtszaak. -/
theorem wissen : AVG.art17_wissen .onrechtmatigVerwerkt (nodig := true) = false ∧ AVG.art17_wissen .onrechtmatigVerwerkt = true := by decide

end Wetgeving.WetboekVanStrafrecht.Scenarios.RegisseurScheeuwtTegenActeur
